//! The window and its events.

use crate::draw::{Gpu, Quad};
use crate::text::Texts;
use crate::{Handler, Host, host};
use accesskit::{Action, ActionData, Node, NodeId, Role, TreeId, TreeInfo, TreeUpdate};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use winit::application::ApplicationHandler;
use winit::dpi::{LogicalSize, PhysicalPosition};
use winit::event::{ElementState, Ime, MouseButton, MouseScrollDelta, StartCause, WindowEvent};
use winit::event_loop::{ActiveEventLoop, ControlFlow, EventLoop, EventLoopProxy};
use winit::keyboard::{Key, ModifiersState, NamedKey};
use winit::window::{Window, WindowId};

// What the handler hears about. `std::ui` has the same numbers.
const DRAW: u32 = 1;
const MOVE: u32 = 2;
const DOWN: u32 = 3;
const UP: u32 = 4;
const WHEEL: u32 = 5;
const TYPED: u32 = 6;
const KEY: u32 = 7;
const CLOSE: u32 = 8;
const WAKE: u32 = 9;
const FOCUS: u32 = 10;
const ACTION: u32 = 11;
const TICK: u32 = 12;
const LEAVE: u32 = 13;
const COMPOSE: u32 = 14;

enum Message {
    Wake,
    Access(accesskit_winit::Event),
}

impl From<accesskit_winit::Event> for Message {
    fn from(e: accesskit_winit::Event) -> Message {
        Message::Access(e)
    }
}

static PROXY: Mutex<Option<EventLoopProxy<Message>>> = Mutex::new(None);

pub fn wake() {
    if let Some(p) = &*PROXY.lock().unwrap() {
        let _ = p.send_event(Message::Wake);
    }
}

/// A window that is open.
pub struct Shown {
    pub window: Arc<Window>,
    surface: wgpu::Surface<'static>,
    config: wgpu::SurfaceConfiguration,
    gpu: Gpu,
    access: accesskit_winit::Adapter,
}

impl Shown {
    pub fn draw(&mut self, quads: &[Quad], back: [f32; 4], texts: &mut Texts) {
        use wgpu::CurrentSurfaceTexture as T;
        let frame = match self.surface.get_current_texture() {
            T::Success(f) | T::Suboptimal(f) => f,
            T::Outdated | T::Lost => {
                self.surface.configure(&self.gpu.device, &self.config);
                self.window.request_redraw();
                return;
            }
            _ => return,
        };
        let view = frame.texture.create_view(&Default::default());
        let size = (self.config.width, self.config.height);
        self.gpu.draw(&view, size, quads, back, texts);
        self.window.pre_present_notify();
        self.gpu.queue.present(frame);
    }

    fn resize(&mut self, width: u32, height: u32) {
        if width > 0 && height > 0 {
            (self.config.width, self.config.height) = (width, height);
            self.surface.configure(&self.gpu.device, &self.config);
        }
        self.window.request_redraw();
    }
}

struct App {
    title: String,
    size: LogicalSize<f64>,
    handler: Handler,
    data: *mut u8,
    keys: ModifiersState,
    at: PhysicalPosition<f64>,
    /// When and where the last click was, and how many came before it.
    click: (Instant, PhysicalPosition<f64>, u32),
    wrong: Option<String>,
}

pub fn run(
    title: &str,
    width: f64,
    height: f64,
    handler: Handler,
    data: *mut u8,
) -> Result<(), String> {
    let events = EventLoop::<Message>::with_user_event().build().map_err(|e| e.to_string())?;
    *PROXY.lock().unwrap() = Some(events.create_proxy());
    let mut app = App {
        title: title.into(),
        size: LogicalSize::new(width, height),
        handler,
        data,
        keys: ModifiersState::empty(),
        at: PhysicalPosition::default(),
        click: (Instant::now(), PhysicalPosition::default(), 0),
        wrong: None,
    };
    let done = events.run_app(&mut app).map_err(|e| e.to_string());
    *PROXY.lock().unwrap() = None;
    host(|h| {
        h.shown = None;
        h.quit = false;
    });
    match app.wrong {
        Some(e) => Err(e),
        None => done,
    }
}

impl App {
    fn open(&self, events: &ActiveEventLoop) -> Result<Shown, String> {
        let wanted = Window::default_attributes()
            .with_title(&self.title)
            .with_inner_size(self.size)
            // Screen readers have to know the window before it shows.
            .with_visible(false);
        let window = Arc::new(events.create_window(wanted).map_err(|e| e.to_string())?);
        let proxy = PROXY.lock().unwrap().clone().expect("it was set before");
        let access = accesskit_winit::Adapter::with_event_loop_proxy(events, &window, proxy);
        let instance = wgpu::Instance::default();
        let surface = instance.create_surface(window.clone()).map_err(|e| e.to_string())?;
        let mut format = wgpu::TextureFormat::Bgra8Unorm;
        let (gpu, adapter) = Gpu::new(&instance, Some(&surface), |a| {
            // Colors are mixed as they are, which is what designs are made for.
            let all = surface.get_capabilities(a).formats;
            format = all.iter().copied().find(|f| !f.has_srgb_suffix()).unwrap_or(all[0]);
            format
        })?;
        let size = window.inner_size();
        let mut config = surface
            .get_default_config(&adapter, size.width.max(1), size.height.max(1))
            .ok_or("the screen does not fit the GPU")?;
        config.format = format;
        surface.configure(&gpu.device, &config);
        window.set_visible(true);
        Ok(Shown { window, surface, config, gpu, access })
    }

    fn tell(&self, kind: u32, x: f64, y: f64, text: &str, flags: u32) {
        (self.handler)(self.data, kind, x, y, text.as_ptr(), text.len(), flags);
    }

    /// The same with the pointer's position.
    fn point(&self, kind: u32, flags: u32) {
        let at = self.at.to_logical::<f64>(host(|h| h.scale) as f64);
        self.tell(kind, at.x, at.y, "", flags | self.held() << 4);
    }

    /// 1 for Shift, 2 for the key of shortcuts, and 4 for the one that goes by words.
    fn held(&self) -> u32 {
        let k = self.keys;
        let (main, word) = if cfg!(target_os = "macos") {
            (k.super_key(), k.alt_key())
        } else {
            (k.control_key(), k.control_key())
        };
        k.shift_key() as u32 | (main as u32) << 1 | (word as u32) << 2
    }

    fn after(&self, events: &ActiveEventLoop) {
        let (quit, again) = host(|h| (h.quit, h.again.take()));
        if quit {
            events.exit();
        }
        if let Some(ms) = again {
            let at = Instant::now() + Duration::from_millis(ms);
            events.set_control_flow(ControlFlow::WaitUntil(at));
        }
    }

    fn key(&self, key: &Key, text: Option<&str>) {
        let name = match key {
            Key::Named(n) => match n {
                NamedKey::Enter => "Enter",
                NamedKey::Tab => "Tab",
                NamedKey::Space => "Space",
                NamedKey::Backspace => "Backspace",
                NamedKey::Delete => "Delete",
                NamedKey::Escape => "Escape",
                NamedKey::ArrowLeft => "Left",
                NamedKey::ArrowRight => "Right",
                NamedKey::ArrowUp => "Up",
                NamedKey::ArrowDown => "Down",
                NamedKey::Home => "Home",
                NamedKey::End => "End",
                NamedKey::PageUp => "PageUp",
                NamedKey::PageDown => "PageDown",
                _ => return,
            },
            Key::Character(c) => c,
            _ => return,
        };
        self.tell(KEY, 0.0, 0.0, name, self.held());
        let command = self.keys.super_key() || self.keys.control_key() && !self.keys.alt_key();
        if let Some(t) = text
            && !command
            && !t.chars().any(char::is_control)
        {
            self.tell(TYPED, 0.0, 0.0, t, 0);
        }
    }
}

impl ApplicationHandler<Message> for App {
    fn resumed(&mut self, events: &ActiveEventLoop) {
        if host(|h| h.shown.is_some()) {
            return;
        }
        match self.open(events) {
            Ok(s) => host(|h| {
                h.scale = s.window.scale_factor() as f32;
                h.texts.changed = !h.texts.atlas.is_empty();
                s.window.request_redraw();
                h.shown = Some(s);
            }),
            Err(e) => {
                self.wrong = Some(e);
                events.exit();
            }
        }
    }

    fn new_events(&mut self, events: &ActiveEventLoop, cause: StartCause) {
        if let StartCause::ResumeTimeReached { .. } = cause {
            events.set_control_flow(ControlFlow::Wait);
            self.tell(TICK, 0.0, 0.0, "", 0);
            self.after(events);
        }
    }

    fn user_event(&mut self, events: &ActiveEventLoop, m: Message) {
        match m {
            Message::Wake => self.tell(WAKE, 0.0, 0.0, "", 0),
            Message::Access(e) => match e.window_event {
                accesskit_winit::WindowEvent::ActionRequested(r) => {
                    let id = r.target_node.0.to_string();
                    let kind = match r.action {
                        Action::Click => 1,
                        Action::Focus => 2,
                        Action::SetValue => 3,
                        _ => return,
                    };
                    let value = match r.data {
                        Some(ActionData::Value(v)) => v.to_string(),
                        _ => String::new(),
                    };
                    self.tell(ACTION, 0.0, 0.0, &format!("{id} {value}"), kind);
                }
                _ => host(|h| {
                    if let Some(s) = &h.shown {
                        s.window.request_redraw();
                    }
                }),
            },
        }
        self.after(events);
    }

    fn window_event(&mut self, events: &ActiveEventLoop, _: WindowId, e: WindowEvent) {
        host(|h| {
            if let Some(s) = &mut h.shown {
                s.access.process_event(&s.window, &e);
            }
        });
        match e {
            WindowEvent::RedrawRequested => {
                let size = host(|h| {
                    let s = h.shown.as_ref()?;
                    Some(s.window.inner_size().to_logical::<f64>(h.scale as f64))
                });
                if let Some(size) = size {
                    self.tell(DRAW, size.width, size.height, "", 0);
                }
            }
            WindowEvent::Resized(size) => host(|h| {
                if let Some(s) = &mut h.shown {
                    s.resize(size.width, size.height);
                }
            }),
            WindowEvent::ScaleFactorChanged { scale_factor, .. } => {
                host(|h| h.scale = scale_factor as f32)
            }
            WindowEvent::ThemeChanged(_) => host(|h| {
                if let Some(s) = &h.shown {
                    s.window.request_redraw();
                }
            }),
            WindowEvent::CloseRequested => self.tell(CLOSE, 0.0, 0.0, "", 0),
            WindowEvent::Focused(on) => self.tell(FOCUS, 0.0, 0.0, "", on as u32),
            WindowEvent::ModifiersChanged(m) => self.keys = m.state(),
            WindowEvent::CursorMoved { position, .. } => {
                self.at = position;
                self.point(MOVE, 0);
            }
            WindowEvent::CursorLeft { .. } => self.tell(LEAVE, 0.0, 0.0, "", 0),
            WindowEvent::MouseInput { state, button: MouseButton::Left, .. } => {
                if state == ElementState::Released {
                    self.point(UP, 0);
                } else {
                    let (when, at, count) = self.click;
                    let near = (at.x - self.at.x).hypot(at.y - self.at.y) < 8.0;
                    let count = match when.elapsed() < Duration::from_millis(400) && near {
                        true => (count + 1).min(3),
                        false => 1,
                    };
                    self.click = (Instant::now(), self.at, count);
                    self.point(DOWN, count);
                }
            }
            WindowEvent::MouseWheel { delta, .. } => {
                let (x, y) = match delta {
                    MouseScrollDelta::LineDelta(x, y) => (x as f64 * 40.0, y as f64 * 40.0),
                    MouseScrollDelta::PixelDelta(p) => {
                        let p = p.to_logical::<f64>(host(|h| h.scale) as f64);
                        (p.x, p.y)
                    }
                };
                self.tell(WHEEL, x, y, "", 0);
            }
            WindowEvent::KeyboardInput { event, is_synthetic: false, .. }
                if event.state == ElementState::Pressed =>
            {
                self.key(&event.logical_key, event.text.as_deref());
            }
            WindowEvent::Ime(Ime::Commit(text)) => self.tell(TYPED, 0.0, 0.0, &text, 0),
            WindowEvent::Ime(Ime::Preedit(text, _)) => self.tell(COMPOSE, 0.0, 0.0, &text, 0),
            _ => return,
        }
        self.after(events);
    }
}

// Screen readers

pub fn node(role: u32, [x0, y0, x1, y1]: [f64; 4], label: &str, value: &str, flags: u32) -> Node {
    let role = match role {
        0 => Role::Window,
        1 => Role::Label,
        2 => Role::Button,
        3 => Role::TextInput,
        4 => Role::PasswordInput,
        5 => Role::CheckBox,
        6 => Role::Heading,
        7 => Role::List,
        8 => Role::ListItem,
        _ => Role::GenericContainer,
    };
    let mut n = Node::new(role);
    n.set_bounds(accesskit::Rect { x0, y0, x1, y1 });
    if role == Role::Label {
        // The text of a label is its value.
        n.set_value(label);
    } else if !label.is_empty() {
        n.set_label(label);
    }
    if role == Role::TextInput {
        n.set_value(value);
        n.add_action(Action::SetValue);
    }
    if role == Role::CheckBox {
        let on = flags & 2 != 0;
        n.set_toggled(if on { accesskit::Toggled::True } else { accesskit::Toggled::False });
    }
    if flags & 1 != 0 {
        n.set_disabled();
    } else if matches!(role, Role::Button | Role::CheckBox) {
        n.add_action(Action::Click);
        n.add_action(Action::Focus);
    } else if matches!(role, Role::TextInput | Role::PasswordInput) {
        n.add_action(Action::Focus);
    }
    n
}

/// Hands the elements of this frame to screen readers, if there are any.
pub fn tell_readers(h: &mut Host) {
    let nodes = std::mem::take(&mut h.nodes);
    let focus = NodeId(h.focus);
    let Some(s) = &mut h.shown else { return };
    s.access.update_if_active(|| {
        let mut children: std::collections::HashMap<u64, Vec<NodeId>> = Default::default();
        for (id, _, parent) in nodes.iter().skip(1) {
            children.entry(*parent).or_default().push(*id);
        }
        let root = nodes.first().map_or(NodeId(0), |n| n.0);
        let all = nodes.into_iter().map(|(id, mut n, _)| {
            n.set_children(children.remove(&id.0).unwrap_or_default());
            (id, n)
        });
        TreeUpdate {
            nodes: all.collect(),
            tree: Some(TreeInfo::new(root)),
            tree_id: TreeId::ROOT,
            focus,
        }
    });
}

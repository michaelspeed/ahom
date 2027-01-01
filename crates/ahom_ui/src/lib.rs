//! What `std::ui` needs from the system: a window, its events, drawing on the GPU, text, the
//! clipboard and screen readers. Everything else, such as elements and layout, is written in Ahom.
//!
//! The functions at the end are what `std::ui` calls. All of them belong on the thread of `main`,
//! except for `ahom_ui_wake`.

mod draw;
mod text;
mod window;

/// Programs without windows have this alone.
#[cfg(feature = "runtime")]
#[path = "../../ahom_native/src/rt.rs"]
mod rt;

use draw::{Picture, Quad};
use std::cell::RefCell;
use std::slice::from_raw_parts;
use text::{Font, Texts};
use window::Shown;

unsafe extern "C" {
    /// Of the runtime, whichever it is.
    fn ahom_push_str(to: *mut u8, text: *const u8, len: usize);
}

/// Everything that lasts between two calls. It is never borrowed while Ahom code runs.
#[derive(Default)]
struct Host {
    shown: Option<Shown>,
    texts: Texts,
    quads: Vec<Quad>,
    clips: Vec<[f32; 4]>,
    /// Pixels for each unit of length.
    scale: f32,
    nodes: Vec<(accesskit::NodeId, accesskit::Node, u64)>,
    focus: u64,
    /// When to look at the program again without an event, in milliseconds.
    again: Option<u64>,
    quit: bool,
    clipboard: Option<arboard::Clipboard>,
    /// For drawing without a window.
    picture: Option<Picture>,
}

thread_local! {
    static HOST: RefCell<Host> = RefCell::new(Host { scale: 1.0, ..Default::default() });
}

fn host<R>(f: impl FnOnce(&mut Host) -> R) -> R {
    HOST.with_borrow_mut(f)
}

unsafe fn str<'a>(p: *const u8, len: usize) -> &'a str {
    // Texts of Ahom are always UTF-8.
    unsafe { std::str::from_utf8_unchecked(from_raw_parts(p, len)) }
}

/// `0xrrggbbaa`, with the color multiplied by the last part.
fn color(c: u32) -> [f32; 4] {
    let [r, g, b, a] = c.to_be_bytes().map(|x| x as f32 / 255.0);
    [r * a, g * a, b * a, a]
}

impl Host {
    fn clip(&self) -> [f32; 4] {
        self.clips.last().copied().unwrap_or([-1e6, -1e6, 2e6, 2e6])
    }

    /// Texts keep the sharp edges that they were made with only on whole pixels.
    fn text(&mut self, x: f32, y: f32, text: &str, font: Font, wrap: f32, tint: [f32; 4]) {
        let (s, clip) = (self.scale, self.clip());
        let (x, y) = (x * s, (y * s).round());
        self.texts.draw(text, font, wrap, s, |g| {
            self.quads.push(Quad {
                rect: [(x + g.x).floor(), y + g.y, g.width, g.height],
                clip,
                uv: g.uv,
                color: if g.colored { [tint[3]; 4] } else { tint },
                edge: [0.0; 4],
                shape: [0.0, 0.0, 0.0, if g.colored { 2.0 } else { 1.0 }],
            });
        });
    }
}

type Handler = extern "C" fn(*mut u8, u32, f64, f64, *const u8, usize, u32);

/// Opens a window, and calls `handler` for each event until the program quits. Gives 0, or 1 if
/// there is no way to open one.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_ui_run(
    title: *const u8,
    len: usize,
    width: f64,
    height: f64,
    handler: Handler,
    data: *mut u8,
) -> i32 {
    let title = unsafe { str(title, len) };
    match window::run(title, width, height, handler, data) {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("no window can open: {e}");
            1
        }
    }
}

/// Asks for a call with the event `DRAW`.
#[unsafe(no_mangle)]
pub extern "C" fn ahom_ui_redraw() {
    host(|h| {
        if let Some(s) = &h.shown {
            s.window.request_redraw();
        }
    });
}

/// Asks for a call with the event `TICK` after a while.
#[unsafe(no_mangle)]
pub extern "C" fn ahom_ui_again(ms: u64) {
    host(|h| h.again = Some(ms));
}

/// Asks for a call with the event `WAKE`. Any thread can do this.
#[unsafe(no_mangle)]
pub extern "C" fn ahom_ui_wake() {
    window::wake();
}

#[unsafe(no_mangle)]
pub extern "C" fn ahom_ui_quit() {
    host(|h| h.quit = true);
}

#[unsafe(no_mangle)]
pub extern "C" fn ahom_ui_is_dark() -> bool {
    host(|h| h.shown.as_ref().is_some_and(|s| s.window.theme() == Some(winit::window::Theme::Dark)))
}

/// 0 for the arrow, 1 for the hand, 2 for text.
#[unsafe(no_mangle)]
pub extern "C" fn ahom_ui_cursor(kind: u32) {
    use winit::window::CursorIcon as C;
    let icon = [C::Default, C::Pointer, C::Text][kind.min(2) as usize];
    host(|h| {
        if let Some(s) = &h.shown {
            s.window.set_cursor(icon);
        }
    });
}

/// Where text is being typed, so that the system can show suggestions next to it.
#[unsafe(no_mangle)]
pub extern "C" fn ahom_ui_typing(on: bool, x: f64, y: f64, height: f64) {
    use winit::dpi::{LogicalPosition, LogicalSize};
    host(|h| {
        if let Some(s) = &h.shown {
            s.window.set_ime_allowed(on);
            if on {
                s.window
                    .set_ime_cursor_area(LogicalPosition::new(x, y), LogicalSize::new(1.0, height));
            }
        }
    });
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_ui_copy(text: *const u8, len: usize) {
    let text = unsafe { str(text, len) };
    host(|h| {
        if h.clipboard.is_none() {
            h.clipboard = arboard::Clipboard::new().ok();
        }
        if let Some(c) = &mut h.clipboard {
            let _ = c.set_text(text);
        }
    });
}

/// Moves the text of the clipboard into an empty `String`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_ui_paste(to: *mut u8) {
    let text = host(|h| {
        if h.clipboard.is_none() {
            h.clipboard = arboard::Clipboard::new().ok();
        }
        h.clipboard.as_mut().and_then(|c| c.get_text().ok()).unwrap_or_default()
    });
    unsafe { ahom_push_str(to, text.as_ptr(), text.len()) };
}

// Text

/// Writes the width and the height. With `wrap` below 0, only line breaks end a line.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_ui_measure(
    text: *const u8,
    len: usize,
    size: f64,
    weight: u32,
    wrap: f64,
    out: *mut f64,
) {
    let (text, font) = (unsafe { str(text, len) }, Font::new(size, weight));
    let (w, h) = host(|h| h.texts.size(text, font, wrap as f32, h.scale));
    unsafe { *out = w as f64 };
    unsafe { *out.add(1) = h as f64 };
}

/// Writes the position and the height of the line in front of the byte `index`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_ui_caret(
    text: *const u8,
    len: usize,
    size: f64,
    weight: u32,
    wrap: f64,
    index: usize,
    out: *mut f64,
) {
    let (text, font) = (unsafe { str(text, len) }, Font::new(size, weight));
    let found = host(|h| h.texts.caret(text, font, wrap as f32, h.scale, index));
    for (i, x) in found.into_iter().enumerate() {
        unsafe { *out.add(i) = x as f64 };
    }
}

/// The byte in front of which a click belongs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_ui_hit(
    text: *const u8,
    len: usize,
    size: f64,
    weight: u32,
    wrap: f64,
    x: f64,
    y: f64,
) -> usize {
    let (text, font) = (unsafe { str(text, len) }, Font::new(size, weight));
    host(|h| h.texts.hit(text, font, wrap as f32, h.scale, x as f32, y as f32))
}

// Drawing

#[unsafe(no_mangle)]
pub extern "C" fn ahom_ui_begin() {
    host(|h| {
        h.quads.clear();
        h.clips.clear();
        h.nodes.clear();
        h.texts.next_frame();
    });
}

/// A box with round corners. `soft` blurs its edge by that much, as for a shadow.
#[unsafe(no_mangle)]
pub extern "C" fn ahom_ui_box(
    x: f64,
    y: f64,
    width: f64,
    height: f64,
    radius: f64,
    fill: u32,
    edge_width: f64,
    edge: u32,
    soft: f64,
) {
    host(|h| {
        let s = h.scale;
        // Edges on whole pixels are sharp.
        let snap = |v: f64| (v as f32 * s).round();
        let (left, top) = (snap(x), snap(y));
        h.quads.push(Quad {
            rect: [left, top, snap(x + width) - left, snap(y + height) - top],
            clip: h.clip(),
            uv: [0.0; 4],
            color: color(fill),
            edge: color(edge),
            shape: [radius as f32 * s, (edge_width as f32 * s).round(), soft as f32 * s, 0.0],
        });
    });
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_ui_text(
    x: f64,
    y: f64,
    text: *const u8,
    len: usize,
    size: f64,
    weight: u32,
    wrap: f64,
    tint: u32,
) {
    let (text, font) = (unsafe { str(text, len) }, Font::new(size, weight));
    host(|h| h.text(x as f32, y as f32, text, font, wrap as f32, color(tint)));
}

/// Until `ahom_ui_unclip`, only what is inside of this box shows.
#[unsafe(no_mangle)]
pub extern "C" fn ahom_ui_clip(x: f64, y: f64, width: f64, height: f64) {
    host(|h| {
        let s = h.scale;
        let [l, t, w, b] = h.clip();
        let left = l.max((x as f32 * s).round());
        let top = t.max((y as f32 * s).round());
        let right = (l + w).min(((x + width) as f32 * s).round());
        let bottom = (t + b).min(((y + height) as f32 * s).round());
        h.clips.push([left, top, (right - left).max(0.0), (bottom - top).max(0.0)]);
    });
}

#[unsafe(no_mangle)]
pub extern "C" fn ahom_ui_unclip() {
    host(|h| h.clips.pop());
}

/// Tells screen readers about an element. The first one is the window. `flags` has 1 for one that
/// cannot be used now, 2 for one that is switched on, and 4 for one that has the focus.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_ui_node(
    id: u64,
    parent: u64,
    role: u32,
    x: f64,
    y: f64,
    width: f64,
    height: f64,
    label: *const u8,
    label_len: usize,
    value: *const u8,
    value_len: usize,
    flags: u32,
) {
    let (label, value) = unsafe { (str(label, label_len), str(value, value_len)) };
    host(|h| {
        let s = h.scale as f64;
        let area = [x * s, y * s, (x + width) * s, (y + height) * s];
        let node = window::node(role, area, label, value, flags);
        if flags & 4 != 0 || h.nodes.is_empty() {
            h.focus = id;
        }
        h.nodes.push((accesskit::NodeId(id), node, parent));
    });
}

/// Shows what was drawn since `ahom_ui_begin`.
#[unsafe(no_mangle)]
pub extern "C" fn ahom_ui_end(background: u32) {
    host(|h| {
        let back = color(background);
        window::tell_readers(h);
        if let Some(s) = &mut h.shown {
            s.draw(&h.quads, back, &mut h.texts);
        } else if let Some(p) = &mut h.picture {
            p.draw(&h.quads, back, &mut h.texts);
        }
    });
}

/// From now on, drawing goes to a picture of this size, and no window is needed.
#[unsafe(no_mangle)]
pub extern "C" fn ahom_ui_picture(width: f64, height: f64, scale: f64) -> bool {
    let made = Picture::new((width * scale) as u32, (height * scale) as u32);
    host(|h| {
        h.scale = scale as f32;
        h.picture = made;
        h.picture.is_some()
    })
}

/// Saves the picture as a BMP file.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_ui_save(path: *const u8, len: usize) -> bool {
    let path = unsafe { str(path, len) };
    let bytes = host(|h| h.picture.as_ref().and_then(|p| p.bmp()));
    bytes.is_some_and(|b| std::fs::write(path, b).is_ok())
}

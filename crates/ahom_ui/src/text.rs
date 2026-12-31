//! Lays out text, and keeps pictures of the glyphs that it needs.

use parley::layout::{Affinity, Cursor};
use parley::{
    FontContext, FontWeight, GenericFamily, Layout, LayoutContext, LineHeight,
    PositionedLayoutItem, StyleProperty,
};
use std::collections::HashMap;
use swash::scale::{Render, ScaleContext, Source, StrikeWith, image::Content};
use swash::zeno::{Format, Vector};

/// The width and height of the picture that holds all glyphs.
pub const ATLAS: u32 = 2048;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Font {
    /// In hundredths.
    size: u32,
    weight: u32,
}

impl Font {
    pub fn new(size: f64, weight: u32) -> Font {
        Font { size: (size * 100.0) as u32, weight }
    }
}

#[derive(PartialEq, Eq, Hash)]
struct Key {
    text: String,
    font: Font,
    wrap: u32,
    scale: u32,
}

struct Laid {
    layout: Layout<()>,
    /// The last frame that used it.
    used: u64,
}

#[derive(PartialEq, Eq, Hash)]
struct GlyphKey {
    font: (u64, u32),
    glyph: u32,
    size: u32,
    /// Quarters of a pixel.
    shift: u8,
    coords: Vec<i16>,
}

/// A glyph in the picture, with its place relative to that of the text.
#[derive(Clone, Copy, Default)]
pub struct Drawn {
    pub x: f32,
    pub y: f32,
    pub width: f32,
    pub height: f32,
    pub uv: [f32; 4],
    pub colored: bool,
}

pub struct Texts {
    fonts: FontContext,
    context: LayoutContext<()>,
    scaler: ScaleContext,
    laid: HashMap<Key, Laid>,
    frame: u64,
    glyphs: HashMap<GlyphKey, Drawn>,
    /// The pixels of all glyphs, and whether they changed since the GPU got them.
    pub atlas: Vec<u8>,
    pub changed: bool,
    /// Where the next glyph goes, and how high its row is.
    next: [u32; 3],
}

impl Default for Texts {
    fn default() -> Texts {
        Texts {
            fonts: FontContext::new(),
            context: LayoutContext::new(),
            scaler: ScaleContext::new(),
            laid: HashMap::new(),
            frame: 0,
            glyphs: HashMap::new(),
            atlas: Vec::new(),
            changed: false,
            next: [1, 1, 0],
        }
    }
}

impl Texts {
    pub fn next_frame(&mut self) {
        self.frame += 1;
        let frame = self.frame;
        self.laid.retain(|_, l| l.used + 60 > frame);
        // A frame that needs more than half of the picture would be a strange one.
        if self.next[1] > ATLAS / 2 {
            self.glyphs.clear();
            self.next = [1, 1, 0];
            self.atlas.fill(0);
            self.changed = true;
        }
    }

    fn laid(&mut self, text: &str, font: Font, wrap: f32, scale: f32) -> &Layout<()> {
        let key = Key { text: text.into(), font, wrap: wrap.to_bits(), scale: scale.to_bits() };
        let frame = self.frame;
        let (fonts, context) = (&mut self.fonts, &mut self.context);
        let l = self.laid.entry(key).or_insert_with(|| {
            let mut b = context.ranged_builder(fonts, text, scale, true);
            b.push_default(GenericFamily::SystemUi);
            b.push_default(StyleProperty::FontSize(font.size as f32 / 100.0));
            b.push_default(StyleProperty::FontWeight(FontWeight::new(font.weight as f32)));
            b.push_default(LineHeight::FontSizeRelative(1.4));
            let mut layout = b.build(text);
            layout.break_all_lines((wrap >= 0.0).then_some(wrap * scale));
            Laid { layout, used: frame }
        });
        l.used = frame;
        &l.layout
    }

    pub fn size(&mut self, text: &str, font: Font, wrap: f32, scale: f32) -> (f32, f32) {
        let l = self.laid(text, font, wrap, scale);
        // Rounding must not make a text wrap in the space that it asked for.
        ((l.full_width() + 0.5).ceil() / scale, l.height() / scale)
    }

    pub fn caret(&mut self, text: &str, font: Font, wrap: f32, s: f32, index: usize) -> [f32; 3] {
        let l = self.laid(text, font, wrap, s);
        let at = Cursor::from_byte_index(l, index, Affinity::Downstream).geometry(l, 1.0);
        [at.x0 as f32 / s, at.y0 as f32 / s, (at.y1 - at.y0) as f32 / s]
    }

    pub fn hit(&mut self, text: &str, font: Font, wrap: f32, s: f32, x: f32, y: f32) -> usize {
        let l = self.laid(text, font, wrap, s);
        Cursor::from_point(l, x * s, y * s).index()
    }

    /// Calls `put` for each glyph of a text.
    pub fn draw(
        &mut self,
        text: &str,
        font: Font,
        wrap: f32,
        scale: f32,
        mut put: impl FnMut(Drawn),
    ) {
        let layout = self.laid(text, font, wrap, scale).clone();
        for item in layout.lines().flat_map(|l| l.items()) {
            let PositionedLayoutItem::GlyphRun(run) = item else { continue };
            let (font, size) = (run.run().font().clone(), run.run().font_size());
            let coords: Vec<i16> =
                run.run().normalized_coords().iter().map(|c| c.to_bits()).collect();
            let bold = run.run().synthesis().embolden();
            for g in run.positioned_glyphs() {
                let shift = ((g.x - g.x.floor()) * 4.0) as u8;
                let key = GlyphKey {
                    font: (font.data.id(), font.index),
                    glyph: g.id,
                    size: size.to_bits(),
                    shift,
                    coords: coords.clone(),
                };
                let found = match self.glyphs.get(&key) {
                    Some(d) => *d,
                    None => {
                        let d = self.paint(&font, &key, size, bold);
                        self.glyphs.insert(key, d);
                        d
                    }
                };
                if found.width > 0.0 {
                    let (x, y) = (g.x.floor() + found.x, g.y.round() + found.y);
                    put(Drawn { x, y, ..found });
                }
            }
        }
    }

    /// Draws a glyph into the picture.
    fn paint(&mut self, font: &parley::FontData, key: &GlyphKey, size: f32, bold: bool) -> Drawn {
        let nothing = Drawn::default();
        let Some(f) = swash::FontRef::from_index(font.data.data(), font.index as usize) else {
            return nothing;
        };
        let mut scaler = self.scaler.builder(f).size(size).normalized_coords(&key.coords).build();
        let sources =
            [Source::ColorOutline(0), Source::ColorBitmap(StrikeWith::BestFit), Source::Outline];
        let image = Render::new(&sources)
            .format(Format::Alpha)
            .offset(Vector::new(key.shift as f32 / 4.0, 0.0))
            .embolden(if bold { size / 40.0 } else { 0.0 })
            .render(&mut scaler, key.glyph as u16);
        let Some(image) = image else { return nothing };
        let (w, h) = (image.placement.width, image.placement.height);
        if w == 0 || h == 0 || w + 2 > ATLAS {
            return nothing;
        }
        if self.next[0] + w + 1 > ATLAS {
            self.next = [1, self.next[1] + self.next[2] + 1, 0];
        }
        let [x, y, row] = self.next;
        if y + h + 1 > ATLAS {
            // The next frame starts over with an empty picture.
            return nothing;
        }
        self.next = [x + w + 1, y, row.max(h)];
        self.atlas.resize((ATLAS * ATLAS * 4) as usize, 0);
        let colored = image.content == Content::Color;
        for j in 0..h {
            for i in 0..w {
                let to = (((y + j) * ATLAS + x + i) * 4) as usize;
                let from = (j * w + i) as usize;
                let px = if colored {
                    let [r, g, b, a] = image.data[from * 4..from * 4 + 4].try_into().unwrap();
                    let by = |c: u8| (c as u32 * a as u32 / 255) as u8;
                    [by(r), by(g), by(b), a]
                } else {
                    [image.data[from]; 4]
                };
                self.atlas[to..to + 4].copy_from_slice(&px);
            }
        }
        self.changed = true;
        Drawn {
            x: image.placement.left as f32,
            y: -image.placement.top as f32,
            width: w as f32,
            height: h as f32,
            uv: [x as f32, y as f32, w as f32, h as f32],
            colored,
        }
    }
}

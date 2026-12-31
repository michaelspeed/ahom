struct Quad {
    @location(0) rect: vec4f,
    @location(1) clip: vec4f,
    @location(2) uv: vec4f,
    @location(3) color: vec4f,
    @location(4) edge: vec4f,
    // The radius, the width of the edge, the blur, and what it is: 0 for a box, 1 for a glyph, 2
    // for one with colors of its own.
    @location(5) shape: vec4f,
}

struct Point {
    @builtin(position) at: vec4f,
    @location(0) @interpolate(flat) rect: vec4f,
    @location(1) @interpolate(flat) clip: vec4f,
    @location(2) uv: vec2f,
    @location(3) @interpolate(flat) color: vec4f,
    @location(4) @interpolate(flat) edge: vec4f,
    @location(5) @interpolate(flat) shape: vec4f,
}

@group(0) @binding(0) var<uniform> size: vec4f;
@group(0) @binding(1) var atlas: texture_2d<f32>;

@vertex
fn corner(@builtin(vertex_index) i: u32, q: Quad) -> Point {
    let c = vec2f(f32((0x32u >> i) & 1u), f32((0x2cu >> i) & 1u));
    // A blur reaches further than the box.
    let more = q.shape.z;
    let at = q.rect.xy - more + c * (q.rect.zw + 2.0 * more);
    var out: Point;
    out.at = vec4f(at.x / size.x * 2.0 - 1.0, 1.0 - at.y / size.y * 2.0, 0.0, 1.0);
    out.rect = q.rect;
    out.clip = q.clip;
    out.uv = q.uv.xy + c * q.uv.zw;
    out.color = q.color;
    out.edge = q.edge;
    out.shape = q.shape;
    return out;
}

// How far a point is outside of a box with round corners.
fn outside(p: vec2f, rect: vec4f, radius: f32) -> f32 {
    let half = rect.zw * 0.5;
    let r = min(radius, min(half.x, half.y));
    let d = abs(p - rect.xy - half) - half + r;
    return length(max(d, vec2f(0.0))) + min(max(d.x, d.y), 0.0) - r;
}

@fragment
fn paint(p: Point) -> @location(0) vec4f {
    let at = p.at.xy;
    if any(at < p.clip.xy) || any(at > p.clip.xy + p.clip.zw) {
        discard;
    }
    if p.shape.w > 0.5 {
        let t = textureLoad(atlas, vec2i(p.uv), 0);
        return p.color * t;
    }
    let d = outside(at, p.rect, p.shape.x);
    if p.shape.z > 0.0 {
        return p.color * (1.0 - smoothstep(-p.shape.z, p.shape.z, d));
    }
    let whole = clamp(0.5 - d, 0.0, 1.0);
    let inner = clamp(0.5 - d - p.shape.y, 0.0, 1.0);
    if p.shape.y <= 0.0 {
        return p.color * whole;
    }
    return p.color * inner + p.edge * (whole - inner);
}

//! Draws boxes and glyphs with one pipeline. Each is a quad with a few numbers.

use crate::text::{ATLAS, Texts};
use bytemuck::{Pod, Zeroable};
use pollster::block_on;

#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable)]
pub struct Quad {
    pub rect: [f32; 4],
    pub clip: [f32; 4],
    /// Where a glyph is in the picture of all glyphs.
    pub uv: [f32; 4],
    pub color: [f32; 4],
    pub edge: [f32; 4],
    /// See `draw.wgsl`.
    pub shape: [f32; 4],
}

pub struct Gpu {
    pub device: wgpu::Device,
    pub queue: wgpu::Queue,
    pipeline: wgpu::RenderPipeline,
    size: wgpu::Buffer,
    atlas: wgpu::Texture,
    group: wgpu::BindGroup,
    quads: wgpu::Buffer,
}

impl Gpu {
    /// `format` picks the kind of pixels that the target has.
    pub fn new(
        instance: &wgpu::Instance,
        surface: Option<&wgpu::Surface>,
        format: impl FnOnce(&wgpu::Adapter) -> wgpu::TextureFormat,
    ) -> Result<(Gpu, wgpu::Adapter), String> {
        let options =
            wgpu::RequestAdapterOptions { compatible_surface: surface, ..Default::default() };
        let adapter = block_on(instance.request_adapter(&options)).map_err(|e| e.to_string())?;
        let limits = wgpu::Limits::downlevel_defaults().using_resolution(adapter.limits());
        let wanted = wgpu::DeviceDescriptor { required_limits: limits, ..Default::default() };
        let (device, queue) =
            block_on(adapter.request_device(&wanted)).map_err(|e| e.to_string())?;
        let format = format(&adapter);

        let module = device.create_shader_module(wgpu::include_wgsl!("draw.wgsl"));
        let size = device.create_buffer(&wgpu::BufferDescriptor {
            label: None,
            size: 16,
            usage: wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        let atlas = device.create_texture(&wgpu::TextureDescriptor {
            label: None,
            size: atlas_size(),
            mip_level_count: 1,
            sample_count: 1,
            dimension: wgpu::TextureDimension::D2,
            format: wgpu::TextureFormat::Rgba8Unorm,
            usage: wgpu::TextureUsages::TEXTURE_BINDING | wgpu::TextureUsages::COPY_DST,
            view_formats: &[],
            texture_binding_view_dimension: None,
        });
        let attributes = wgpu::vertex_attr_array![0 => Float32x4, 1 => Float32x4, 2 => Float32x4,
            3 => Float32x4, 4 => Float32x4, 5 => Float32x4];
        let pipeline = device.create_render_pipeline(&wgpu::RenderPipelineDescriptor {
            label: None,
            layout: None,
            vertex: wgpu::VertexState {
                module: &module,
                entry_point: Some("corner"),
                compilation_options: Default::default(),
                buffers: &[Some(wgpu::VertexBufferLayout {
                    array_stride: size_of::<Quad>() as u64,
                    step_mode: wgpu::VertexStepMode::Instance,
                    attributes: &attributes,
                })],
            },
            primitive: Default::default(),
            depth_stencil: None,
            multisample: Default::default(),
            fragment: Some(wgpu::FragmentState {
                module: &module,
                entry_point: Some("paint"),
                compilation_options: Default::default(),
                targets: &[Some(wgpu::ColorTargetState {
                    format,
                    blend: Some(wgpu::BlendState::PREMULTIPLIED_ALPHA_BLENDING),
                    write_mask: wgpu::ColorWrites::ALL,
                })],
            }),
            multiview_mask: None,
            cache: None,
        });
        let group = device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: None,
            layout: &pipeline.get_bind_group_layout(0),
            entries: &[
                wgpu::BindGroupEntry { binding: 0, resource: size.as_entire_binding() },
                wgpu::BindGroupEntry {
                    binding: 1,
                    resource: wgpu::BindingResource::TextureView(
                        &atlas.create_view(&Default::default()),
                    ),
                },
            ],
        });
        let quads = quad_buffer(&device, 1 << 16);
        Ok((Gpu { device, queue, pipeline, size, atlas, group, quads }, adapter))
    }

    /// Draws on something that is `width` by `height` pixels large.
    pub fn draw(
        &mut self,
        on: &wgpu::TextureView,
        (width, height): (u32, u32),
        quads: &[Quad],
        back: [f32; 4],
        texts: &mut Texts,
    ) {
        if std::mem::take(&mut texts.changed) {
            self.queue.write_texture(
                self.atlas.as_image_copy(),
                &texts.atlas,
                wgpu::TexelCopyBufferLayout {
                    offset: 0,
                    bytes_per_row: Some(ATLAS * 4),
                    rows_per_image: None,
                },
                atlas_size(),
            );
        }
        let bytes: &[u8] = bytemuck::cast_slice(quads);
        if bytes.len() as u64 > self.quads.size() {
            self.quads = quad_buffer(&self.device, (bytes.len() as u64).next_power_of_two());
        }
        self.queue.write_buffer(&self.quads, 0, bytes);
        let size = [width as f32, height as f32, 0.0, 0.0];
        self.queue.write_buffer(&self.size, 0, bytemuck::cast_slice(&size));
        let [r, g, b, a] = back.map(|c| c as f64);
        let mut commands = self.device.create_command_encoder(&Default::default());
        {
            let mut pass = commands.begin_render_pass(&wgpu::RenderPassDescriptor {
                color_attachments: &[Some(wgpu::RenderPassColorAttachment {
                    view: on,
                    depth_slice: None,
                    resolve_target: None,
                    ops: wgpu::Operations {
                        load: wgpu::LoadOp::Clear(wgpu::Color { r, g, b, a }),
                        store: wgpu::StoreOp::Store,
                    },
                })],
                ..Default::default()
            });
            pass.set_pipeline(&self.pipeline);
            pass.set_bind_group(0, &self.group, &[]);
            pass.set_vertex_buffer(0, self.quads.slice(..));
            pass.draw(0..6, 0..quads.len() as u32);
        }
        self.queue.submit([commands.finish()]);
    }
}

fn atlas_size() -> wgpu::Extent3d {
    wgpu::Extent3d { width: ATLAS, height: ATLAS, depth_or_array_layers: 1 }
}

fn quad_buffer(device: &wgpu::Device, size: u64) -> wgpu::Buffer {
    device.create_buffer(&wgpu::BufferDescriptor {
        label: None,
        size,
        usage: wgpu::BufferUsages::VERTEX | wgpu::BufferUsages::COPY_DST,
        mapped_at_creation: false,
    })
}

/// A target without a window.
pub struct Picture {
    gpu: Gpu,
    target: wgpu::Texture,
}

impl Picture {
    pub fn new(width: u32, height: u32) -> Option<Picture> {
        let format = wgpu::TextureFormat::Bgra8Unorm;
        let (gpu, _) = Gpu::new(&wgpu::Instance::default(), None, |_| format).ok()?;
        let target = gpu.device.create_texture(&wgpu::TextureDescriptor {
            label: None,
            size: wgpu::Extent3d { width, height, depth_or_array_layers: 1 },
            mip_level_count: 1,
            sample_count: 1,
            dimension: wgpu::TextureDimension::D2,
            format,
            usage: wgpu::TextureUsages::RENDER_ATTACHMENT | wgpu::TextureUsages::COPY_SRC,
            view_formats: &[],
            texture_binding_view_dimension: None,
        });
        Some(Picture { gpu, target })
    }

    pub fn draw(&mut self, quads: &[Quad], back: [f32; 4], texts: &mut Texts) {
        let view = self.target.create_view(&Default::default());
        let size = (self.target.width(), self.target.height());
        self.gpu.draw(&view, size, quads, back, texts);
    }

    /// The content of a BMP file.
    pub fn bmp(&self) -> Option<Vec<u8>> {
        let (w, h) = (self.target.width(), self.target.height());
        let row = (w * 4).next_multiple_of(wgpu::COPY_BYTES_PER_ROW_ALIGNMENT);
        let buffer = self.gpu.device.create_buffer(&wgpu::BufferDescriptor {
            label: None,
            size: (row * h) as u64,
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        let mut commands = self.gpu.device.create_command_encoder(&Default::default());
        commands.copy_texture_to_buffer(
            self.target.as_image_copy(),
            wgpu::TexelCopyBufferInfo {
                buffer: &buffer,
                layout: wgpu::TexelCopyBufferLayout {
                    offset: 0,
                    bytes_per_row: Some(row),
                    rows_per_image: None,
                },
            },
            self.target.size(),
        );
        self.gpu.queue.submit([commands.finish()]);
        buffer.slice(..).map_async(wgpu::MapMode::Read, |_| {});
        let _ = self.gpu.device.poll(wgpu::PollType::wait_indefinitely());
        let pixels = buffer.slice(..).get_mapped_range().ok()?;
        let mut out = b"BM".to_vec();
        // The size of the file, and where the pixels start. A negative height starts at the top.
        for n in [54 + w * 4 * h, 0, 54, 40, w, h.wrapping_neg(), 1 | 32 << 16, 0, 0, 0, 0, 0, 0] {
            out.extend(n.to_le_bytes());
        }
        for line in pixels.chunks(row as usize) {
            out.extend(&line[..w as usize * 4]);
        }
        Some(out)
    }
}

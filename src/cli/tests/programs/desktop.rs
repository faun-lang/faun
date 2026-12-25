//! Windows and sound on Linux, against a compositor and a sound server that
//! these tests play.

#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use std::collections::HashMap;
use std::io::{ErrorKind, Read, Write};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};
use std::time::Duration;

use crate::support;

/// Runs a library's example with a server for it, at a path that `variable`
/// names.
fn served(
    library: &str,
    example: &str,
    argument: &str,
    variable: &str,
    serve: impl FnOnce(UnixStream) + Send + 'static,
) -> Output {
    let built = support::BuiltExamples::new(library, &[example]);
    let path: PathBuf = std::env::temp_dir().join(format!("faun-{example}-{}", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let listener = UnixListener::bind(&path).unwrap();
    let child = Command::new(built.0.join(example))
        .arg(argument)
        .env(variable, &path)
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let (stream, _) = listener.accept().unwrap();
    stream
        .set_read_timeout(Some(Duration::from_secs(20)))
        .unwrap();
    let server = std::thread::spawn(move || serve(stream));
    let output = child.wait_with_output().unwrap();
    server.join().unwrap();
    std::fs::remove_file(&path).unwrap();
    output
}

/// Reads `count` bytes, or none where the program has closed the connection.
fn read(stream: &mut UnixStream, count: usize) -> Option<Vec<u8>> {
    let mut bytes = vec![0; count];
    stream.read_exact(&mut bytes).ok().map(|()| bytes)
}

fn size_of(count: u32) -> usize {
    usize::try_from(count).unwrap()
}

/// A picture's place in the shared memory.
struct Buffer {
    offset: u32,
    size: u32,
    is_shown: bool,
}

struct Compositor {
    stream: UnixStream,
    /// What each object of the program's is.
    kinds: HashMap<u32, &'static str>,
    ids: HashMap<&'static str, u32>,
    buffers: HashMap<u32, Buffer>,
    /// What was destroyed while shown, whose memory must stay as it was.
    abandoned: Vec<Buffer>,
    attached: u32,
    presented: u32,
    sizes: Vec<(u32, u32)>,
}

const GLOBALS: [&str; 6] = [
    "wl_compositor",
    "wl_shm",
    "xdg_wm_base",
    "wl_seat",
    "zxdg_decoration_manager_v1",
    "wp_cursor_shape_manager_v1",
];

impl Compositor {
    /// Sends one byte at a time, as a socket may split what it carries anywhere.
    /// A program that has closed the connection receives no more.
    fn event(&mut self, object: u32, opcode: u32, arguments: &[u32]) {
        let size = u32::try_from(8 + 4 * arguments.len()).unwrap();
        let words = [&[object, size << 16 | opcode], arguments].concat();
        for byte in words.iter().flat_map(|word| word.to_le_bytes()) {
            match self.stream.write_all(&[byte]) {
                Err(error) if error.kind() == ErrorKind::BrokenPipe => return,
                sent => sent.unwrap(),
            }
        }
    }

    fn create(&mut self, id: u32, kind: &'static str) {
        self.kinds.insert(id, kind);
        self.ids.insert(kind, id);
    }

    fn global(&mut self, registry: u32, name: u32, interface: &str) {
        let mut text = interface.as_bytes().to_vec();
        text.push(0);
        let length = u32::try_from(text.len()).unwrap();
        text.resize(text.len().next_multiple_of(4), 0);
        let mut arguments = vec![name, length];
        let words = text.as_chunks::<4>().0.iter();
        arguments.extend(words.map(|&word| u32::from_le_bytes(word)));
        arguments.push(1);
        self.event(registry, 0, &arguments);
    }

    fn serve(mut self, mut shown: impl FnMut(&mut Self, u32)) -> Vec<(u32, u32)> {
        self.create(1, "display");
        while let Some(header) = read(&mut self.stream, 8) {
            let [object, second] =
                [0, 4].map(|at| u32::from_le_bytes(header[at..at + 4].try_into().unwrap()));
            let body = read(&mut self.stream, size_of(second >> 16) - 8).unwrap();
            let words: Vec<u32> = body
                .as_chunks::<4>()
                .0
                .iter()
                .map(|&word| u32::from_le_bytes(word))
                .collect();
            self.request(object, second & 0xFFFF, &words, &mut shown);
        }
        self.sizes
    }

    #[expect(clippy::too_many_lines, reason = "one arm for each request")]
    fn request(
        &mut self,
        object: u32,
        opcode: u32,
        words: &[u32],
        shown: &mut impl FnMut(&mut Self, u32),
    ) {
        let last = words.last().copied().unwrap_or(0);
        match (self.kinds[&object], opcode) {
            ("display", 0) => self.event(last, 0, &[0]),
            ("display", 1) => {
                self.create(last, "registry");
                for (name, interface) in (0..).zip(GLOBALS) {
                    self.global(last, name, interface);
                }
            }
            ("registry", _) => {
                let interface = GLOBALS[size_of(words[0])];
                self.create(last, interface);
                if interface == "wl_seat" {
                    self.event(last, 0, &[3]);
                }
            }
            ("wl_seat", 0) => self.create(last, "pointer"),
            ("wl_seat", 1) => self.create(last, "keyboard"),
            ("wl_compositor", 0) => self.create(last, "surface"),
            ("xdg_wm_base", 2) => self.create(words[0], "xdg_surface"),
            ("xdg_surface", 1) => self.create(last, "toplevel"),
            ("wl_shm", 0) => self.create(words[0], "pool"),
            ("zxdg_decoration_manager_v1", 1) => self.create(words[0], "decoration"),
            ("wp_cursor_shape_manager_v1", 1) => self.create(words[0], "shape"),
            ("pool", 0) => {
                self.create(words[0], "buffer");
                let &[_, offset, _, height, stride, _] = words else {
                    panic!("{words:?}")
                };
                let buffer = Buffer {
                    offset,
                    size: height * stride,
                    is_shown: false,
                };
                self.buffers.insert(words[0], buffer);
                self.sizes.push((stride / 4, height));
            }
            ("buffer", 0) => self.destroy(object),
            ("surface", 1) => self.attached = words[0],
            ("surface", 3) => self.create(last, "callback"),
            ("surface", 6) if self.attached == 0 => {
                let [toplevel, surface] = ["toplevel", "xdg_surface"].map(|kind| self.ids[kind]);
                self.event(toplevel, 0, &[0, 0, 0]);
                self.event(surface, 0, &[1]);
            }
            ("surface", 6) => {
                self.show();
                shown(self, self.presented);
            }
            _ => {}
        }
    }

    fn destroy(&mut self, buffer: u32) {
        let destroyed = self.buffers.remove(&buffer).unwrap();
        if destroyed.is_shown {
            self.abandoned.push(destroyed);
        }
        self.event(1, 1, &[buffer]);
    }

    /// Shows the attached picture, which must not lie over one still shown.
    fn show(&mut self) {
        let buffer = &self.buffers[&self.attached];
        let (start, end) = (buffer.offset, buffer.offset + buffer.size);
        let kept = self.buffers.values().chain(&self.abandoned);
        for other in kept.filter(|other| other.is_shown) {
            let apart = end <= other.offset || other.offset + other.size <= start;
            assert!(apart, "a picture shown is not written over");
        }
        self.buffers.get_mut(&self.attached).unwrap().is_shown = true;
        self.presented += 1;
    }

    fn release(&mut self, buffer: u32) {
        if let Some(released) = self.buffers.get_mut(&buffer) {
            released.is_shown = false;
            self.event(buffer, 0, &[]);
        }
    }

    fn next_frame(&mut self) {
        let callback = self.ids["callback"];
        self.event(callback, 0, &[0]);
        self.event(1, 1, &[callback]);
    }
}

/// The compositor keeps each picture until the one after it is shown, resizes the
/// window twice while it does, takes the keyboard away while keys are held, and
/// ends with bytes that are no message.
#[test]
#[expect(clippy::too_many_lines, reason = "the server is most of it")]
fn window_follows_its_compositor() {
    let output = served("wayland", "gradient", "0", "WAYLAND_DISPLAY", |stream| {
        let compositor = Compositor {
            stream,
            kinds: HashMap::new(),
            ids: HashMap::new(),
            buffers: HashMap::new(),
            abandoned: Vec::new(),
            attached: 0,
            presented: 0,
            sizes: Vec::new(),
        };
        let mut earlier = 0;
        let sizes = compositor.serve(move |compositor, count| {
            if earlier != compositor.attached {
                compositor.release(earlier);
            }
            earlier = compositor.attached;
            let keyboard = compositor.ids["keyboard"];
            let toplevel = compositor.ids["toplevel"];
            let surface = compositor.ids["xdg_surface"];
            match count {
                3 => {
                    for code in [30, 42] {
                        compositor.event(keyboard, 3, &[1, 0, code, 1]);
                    }
                    compositor.event(keyboard, 2, &[2, surface]);
                }
                5 | 7 => {
                    compositor.event(toplevel, 0, &[400 - count * 10, 300, 0]);
                    compositor.event(surface, 0, &[count]);
                }
                _ => {}
            }
            if count == 10 {
                compositor.stream.write_all(&[0; 8]).unwrap();
            } else {
                compositor.next_frame();
            }
        });
        assert_eq!(sizes.first(), Some(&(320, 240)));
        assert_eq!(sizes.last(), Some(&(330, 300)));
    });
    let said = String::from_utf8(output.stdout).unwrap();
    let events: Vec<&str> = said
        .lines()
        .filter(|line| !line.starts_with("draw"))
        .collect();
    assert_eq!(
        events,
        [
            "key 4 down",
            "key 225 down",
            "key 4 up",
            "key 225 up",
            "close requested",
            "drew 10 frames"
        ]
    );
}

/// A command of the sound server's, whose values are all numbers.
fn command(code: u32, reply: u32, values: &[u32]) -> Vec<u8> {
    let body: Vec<u8> = [&[code, reply], values]
        .concat()
        .iter()
        .flat_map(|value| [&b"L"[..], &value.to_be_bytes()].concat())
        .collect();
    let size = u32::try_from(body.len()).unwrap();
    let header = [size, u32::MAX, 0, 0, 0].map(u32::to_be_bytes);
    [header.as_flattened(), &body].concat()
}

/// The server asks for frames in odd amounts, and is sent each frame once.
#[test]
#[expect(clippy::too_many_lines, reason = "the server is most of it")]
fn stream_plays_what_its_server_needs() {
    let output = served("pulse", "tone", "20", "PULSE_SERVER", |mut stream| {
        let send = |stream: &mut UnixStream, bytes: &[u8]| {
            for &byte in bytes {
                stream.write_all(&[byte]).unwrap();
            }
        };
        let (mut heard, mut asked) = (Vec::new(), 100);
        while let Some(header) = read(&mut stream, 20) {
            let [size, channel] =
                [0, 4].map(|at| u32::from_be_bytes(header[at..at + 4].try_into().unwrap()));
            let body = read(&mut stream, size_of(size)).unwrap();
            if channel == 9 {
                assert_eq!(body.len() % 8, 0);
                assert!(body.len() <= asked * 8, "no more is played than is needed");
                heard.extend(body);
                asked = 37;
                send(&mut stream, &command(61, u32::MAX, &[9, 37 * 8]));
                continue;
            }
            match body[4] {
                8 => send(&mut stream, &command(2, 1, &[35])),
                9 => send(&mut stream, &command(2, 2, &[1])),
                // The stream's number, what it lacks and its buffer's sizes, with
                // a latency at the end.
                3 => send(&mut stream, &command(2, 3, &[9, 1, 800, 0, 800, 8, 8, 0])),
                12 => send(&mut stream, &command(2, 4, &[])),
                other => panic!("command {other}"),
            }
        }
        let samples: Vec<f32> = heard
            .as_chunks::<4>()
            .0
            .iter()
            .map(|&bytes| f32::from_le_bytes(bytes))
            .collect();
        assert_eq!(samples.len(), 960 * 2);
        for (at, frame) in (0u16..).zip(samples.as_chunks::<2>().0) {
            let turns = f32::from(at) * 440.0 / 48000.0;
            let expected = (turns * std::f32::consts::TAU).sin() * 0.2;
            assert!((frame[0] - expected).abs() < 1e-3, "frame {at}");
            assert!((frame[1] - expected).abs() < 1e-3, "frame {at}");
        }
    });
    assert!(output.status.success());
}

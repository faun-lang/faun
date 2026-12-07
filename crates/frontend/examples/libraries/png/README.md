# png

PNG images for Faun: decoding any PNG file into an `Image` of 8-bit
samples, and encoding an `Image` as a PNG file that decodes back to it
exactly. It is built on the [flate](../flate) library's zlib streams and
the [crc](../crc) library's CRC-32.

The API and its `expect` examples are in [`src/png.fn`](src/png.fn).

## Decisions

- **An image is checked when it is built.** The type's constructor is
  private, so an image comes only from a checked constructor or from
  decoding. Every image can be encoded, so encoding returns the file
  itself, never a `Result`.
- **Decoding returns the color nearest what the file stores.** Grey stays
  grey and a palette becomes RGB. A tRNS chunk adds an alpha channel.
- **A sample is one byte.** A 16-bit sample keeps its high byte, as
  libpng's `png_set_strip_16` does. A narrower one is scaled to the full
  range, so 1-bit white is 255.
- **Every checksum is checked:** each chunk's CRC-32 and the image data's
  Adler-32. Corrupt or truncated input returns an error naming the cause.
- **Encoding filters each row as libpng chooses,** by the smallest sum of
  its bytes taken as signed, and compresses at zlib's default level. A
  caller can choose both.
- **Dropping unused channels is a separate step.** The encoder writes the
  image in its own color. A caller reduces the image first for a smaller
  file.

The library decodes all of [PngSuite](http://www.schaik.com/pngsuite/) to
the pixels pypng gives, and rejects every file PngSuite marks corrupt.

## What it leaves out

- Writing palettes, bit depths other than 8, or interlaced files.
- Reading 16-bit samples whole: decoding keeps their high byte.
- Ancillary chunks: gamma, color spaces, ICC profiles, text, time and
  physical size are skipped, and nothing writes them. The samples are
  returned as the file stores them, uncorrected.
- Animated PNG: an APNG decodes to its default image, its frames skipped.
- Streaming: a file is decoded and encoded whole, in memory.

## Speed

The library is written in the most natural Faun. Where that runs slowly,
the compiler has a bug to fix, and
[notes/compression.md](../../../../../notes/compression.md) lists them.
Nearly all of the decoding time is inflating. The ratchet's suite
measures a round trip through it, in
[`eval/workloads/png`](../../../../../eval/workloads/png).

## Examples

[`examples/topam.fn`](examples/topam.fn) decodes a PNG file on standard
input and writes a PAM file of red, green, blue and alpha, which most
image tools read. [`examples/topng.fn`](examples/topng.fn) is its
reverse, taking `-0` to `-9` and `--unfiltered`:

```sh
faun run examples/topam.fn < fixtures/pngsuite/basn2c08.png > image.pam
faun run examples/topng.fn -- -9 < image.pam > image.png
```

## License

[Zero-Clause BSD](../../../../../LICENSE), as Faun is. PngSuite, in
[`fixtures/pngsuite`](fixtures/pngsuite), is Willem van Schaik's, under
[its own license](fixtures/pngsuite/PngSuite.LICENSE).

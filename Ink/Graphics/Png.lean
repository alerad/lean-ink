import Ink.Graphics.Base

/-!
# PNG, in Lean

Story: `Ink`.

A minimal PNG encoder with no external tools: 8-bit greyscale, unfiltered rows, wrapped in
uncompressed (stored) zlib blocks. The files are larger than a compressing encoder's, and
every viewer reads them.

* `Png.crc32`, `Png.adler32`: the two checksums PNG and zlib require.
* `Png.encode`: a bitmap as the bytes of a PNG file.
-/

namespace Ink.Png

/-- The CRC-32 table of PNG (polynomial `0xEDB88320`). -/
def crcTable : Array UInt32 := Id.run do
  let mut t := Array.mkEmpty 256
  for n in [0:256] do
    let mut c : UInt32 := n.toUInt32
    for _ in [0:8] do
      c := if c &&& 1 == 1 then (0xEDB88320 : UInt32) ^^^ (c >>> 1) else c >>> 1
    t := t.push c
  return t

/-- CRC-32 of a byte string. -/
def crc32 (bs : ByteArray) : UInt32 :=
  let c := bs.foldl (fun c b => crcTable[((c ^^^ b.toUInt32) &&& 0xFF).toNat]! ^^^ (c >>> 8))
    0xFFFFFFFF
  c ^^^ 0xFFFFFFFF

/-- Adler-32 of a byte string (the zlib checksum). -/
def adler32 (bs : ByteArray) : UInt32 :=
  let (a, b) := bs.foldl (fun (a, b) x =>
    let a := (a + x.toUInt32) % 65521
    (a, (b + a) % 65521)) ((1 : UInt32), (0 : UInt32))
  (b <<< 16) ||| a

/-- A 32-bit number, big-endian. -/
def be32 (x : UInt32) : ByteArray :=
  ⟨#[(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]⟩

/-- A PNG chunk: length, type, data, CRC of type and data. -/
def chunk (type : String) (data : ByteArray) : ByteArray :=
  let body := type.toUTF8 ++ data
  be32 data.size.toUInt32 ++ body ++ be32 (crc32 body)

/-- A zlib stream of uncompressed (stored) blocks of at most `65535` bytes. -/
def zlibStored (raw : ByteArray) : ByteArray := Id.run do
  let mut out : ByteArray := ⟨#[0x78, 0x01]⟩
  let n := raw.size
  let mut i := 0
  let mut first := true
  while first || i < n do
    first := false
    let len := min 65535 (n - i)
    let final : UInt8 := if i + len ≥ n then 1 else 0
    let l := len.toUInt16
    let nl := ~~~l
    out := out ++ ⟨#[final, l.toUInt8, (l >>> 8).toUInt8, nl.toUInt8, (nl >>> 8).toUInt8]⟩
    out := out ++ raw.extract i (i + len)
    i := i + len
  return out ++ be32 (adler32 raw)

/-- **A bitmap as a PNG file**: 8-bit greyscale, each row preceded by filter byte `0`. -/
def encode (b : Bitmap) : ByteArray := Id.run do
  let mut raw : ByteArray := ByteArray.emptyWithCapacity ((b.width + 1) * b.height)
  for y in [0:b.height] do
    raw := raw.push 0
    raw := raw ++ b.data.extract (y * b.width) ((y + 1) * b.width)
  let ihdr := be32 b.width.toUInt32 ++ be32 b.height.toUInt32 ++ ⟨#[8, 0, 0, 0, 0]⟩
  return ⟨#[0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A]⟩ ++ chunk "IHDR" ihdr ++
    chunk "IDAT" (zlibStored raw) ++ chunk "IEND" ByteArray.empty

end Ink.Png

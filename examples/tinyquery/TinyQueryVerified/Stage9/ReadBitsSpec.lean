import LeadinTrusted.Semantics
import TinyQueryVerified.Stage9.ReadBitsCaptured

namespace TinyQueryVerified.Stage9.ReadBitsSpec

open LeadinTrusted

/-- The byte at `idx` in `data`, or zero when `idx` is out of bounds. This
is the padding semantics of TinyQuery's safe `load_u64_padded` loader:
missing bytes read as zero. -/
def byteOrZero (data : OdinSlice U8) (idx : Nat) : U8 :=
  if h : idx < data.size then data[idx]'h else (0 : U8)

/-- The bit at absolute bit position `bitIdx` in `data`: bit `bitIdx % 8`
of byte `bitIdx / 8`, with out-of-bounds bytes reading as zero. -/
def sliceBitAt (data : OdinSlice U8) (bitIdx : Nat) : Bool :=
  Nat.testBit (byteOrZero data (bitIdx / 8)).toNat (bitIdx % 8)

end TinyQueryVerified.Stage9.ReadBitsSpec

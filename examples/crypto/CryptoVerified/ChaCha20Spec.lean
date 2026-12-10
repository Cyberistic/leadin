import LeadinTrusted.Semantics
import CryptoVerified.ChaCha20Captured

namespace CryptoVerified.ChaCha20Spec

open LeadinTrusted

def u32RotR (x : U32) (k : U32) : U32 :=
  if k == 0 then x else (x >>> k) ||| (x <<< ((32 : U32) - k))

def quarterRoundInv (a b c d : U32) : U32 × U32 × U32 × U32 :=
  let b1 := (u32RotR b 7) ^^^ c
  let c1 := c - d
  let d1 := (u32RotR d 8) ^^^ a
  let a1 := a - b1
  let b2 := (u32RotR b1 12) ^^^ c1
  let c2 := c1 - d1
  let d2 := (u32RotR d1 16) ^^^ a1
  let a2 := a1 - b2
  (a2, b2, c2, d2)

end CryptoVerified.ChaCha20Spec

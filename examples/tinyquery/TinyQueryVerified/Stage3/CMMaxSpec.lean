import LeadinTrusted.Semantics
import TinyQueryVerified.Stage3.CMMaxCaptured

namespace TinyQueryVerified.Stage3.CMMaxSpec

open LeadinTrusted
open TinyQueryVerified.Stage3.CMMaxCaptured

def cmBucket (h : U64) (r : Fin 4) : Fin 4096 :=
  let shift : U64 := (48 - 16 * r.1).toUInt64
  let val : Nat := ((h >>> shift) &&& (4095 : U64)).toNat
  have hlt : val < 4096 := by
    have : val = (h >>> shift).toNat &&& 4095 := by
      simp [val, UInt64.toNat_and]
    have : (h >>> shift).toNat &&& 4095 ≤ 4095 := Nat.and_le_right
    omega
  ⟨val, hlt⟩

def cmRowGet (cm : CMMax_Sketch) (r : Fin 4) (c : Fin 4096) : U16 :=
  cm.rows[r.1][c.1]

def cmSatU16 (freq : I64) : U16 :=
  if freq >= u16ToI64 (65535 : U16) then (65535 : U16) else i64ToU16 freq

end TinyQueryVerified.Stage3.CMMaxSpec

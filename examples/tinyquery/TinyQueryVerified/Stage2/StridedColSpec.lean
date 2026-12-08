import LeadinTrusted.Semantics
import TinyQueryVerified.Stage2.StridedColCaptured

namespace TinyQueryVerified.Stage2.StridedColSpec

open LeadinTrusted
open TinyQueryVerified.Stage2.StridedColCaptured

def modelReadSlot (buf : OdinSlice I64) (stride : I64) (valid : OdinSlice OdinBool)
    (has_valid : OdinBool) (p : I64) : I64 × OdinBool :=
  if p < 0 then (0, false)
  else if has_valid && (p.toInt ≥ valid.size || !valid[p.toInt.toNat]!) then (0, false)
  else if stride < 0 then (0, false)
  else
    let idx := p * stride
    if idx < 0 || idx.toInt ≥ buf.size then (0, false)
    else (buf[idx.toInt.toNat]!, true)

def modelComposeSel (pi_sel rho : OdinSlice I64) (i : I64) : I64 :=
  if i < 0 || i.toInt ≥ rho.size then -1
  else
    let r := rho[i.toInt.toNat]!
    if r < 0 || r.toInt ≥ pi_sel.size then -1
    else pi_sel[r.toInt.toNat]!

end TinyQueryVerified.Stage2.StridedColSpec

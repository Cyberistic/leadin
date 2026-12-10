import LeadinTrusted.Semantics
import TinyQueryVerified.Stage4.LikePrefixCaptured

namespace TinyQueryVerified.Stage4.LikePrefixSpec

open LeadinTrusted

/-- The three LIKE special bytes: `'%'` (37), `'_'` (95), and `'\\'` (92). -/
def isLikeSpecial (b : U8) : Bool :=
  (b == (37 : U8)) || (b == (95 : U8)) || (b == (92 : U8))

/-- `pfx` is a byte-prefix of `s`: it is no longer than `s` and agrees with
`s` on every index below its own length. -/
def isBytePrefix (pfx s : OdinString) : Prop :=
  pfx.size ≤ s.size ∧
    ∀ j (hj : j < pfx.size) (hs : j < s.size), pfx[j]'hj = s[j]'hs

/-- No byte of `s` is LIKE-special. -/
def noLikeSpecial (s : OdinString) : Prop :=
  ∀ j (hj : j < s.size), isLikeSpecial (s[j]'hj) = false

/-- Every byte of `s` is `0xFF`. -/
def allFF (s : OdinString) : Prop :=
  ∀ j (hj : j < s.size), s[j]'hj = (255 : U8)

end TinyQueryVerified.Stage4.LikePrefixSpec

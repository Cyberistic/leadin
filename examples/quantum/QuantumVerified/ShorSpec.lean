import LeadinTrusted.Semantics
import QuantumVerified.ShorCaptured

namespace QuantumVerified.ShorSpec

open LeadinTrusted
open QuantumVerified.ShorCaptured

/-- Squared norm of an exact Gaussian-integer amplitude `re + im * i`. -/
def zNormSq (z : ZComplex) : Int := z.re.toInt * z.re.toInt + z.im.toInt * z.im.toInt

/-- Squared norm of a two-amplitude qubit pair. -/
def pairNormSq (p : QubitPair) : Int := zNormSq p.a + zNormSq p.b

/-- Squared norm of a four-amplitude two-qubit state. -/
def quadNormSq (q : QubitQuad) : Int :=
  zNormSq q.c00 + zNormSq q.c01 + zNormSq q.c10 + zNormSq q.c11

/-- The sums and differences formed by the scaled Hadamard gate stay inside the
signed 64-bit range, so no wrap-around occurs when applying the gate twice. -/
def pairSafe (p : QubitPair) : Prop :=
  i64MinInt ≤ p.a.re.toInt + p.b.re.toInt ∧ p.a.re.toInt + p.b.re.toInt ≤ i64MaxInt ∧
  i64MinInt ≤ p.a.im.toInt + p.b.im.toInt ∧ p.a.im.toInt + p.b.im.toInt ≤ i64MaxInt ∧
  i64MinInt ≤ p.a.re.toInt - p.b.re.toInt ∧ p.a.re.toInt - p.b.re.toInt ≤ i64MaxInt ∧
  i64MinInt ≤ p.a.im.toInt - p.b.im.toInt ∧ p.a.im.toInt - p.b.im.toInt ≤ i64MaxInt

/-- Negation of both components of `z` does not overflow (neither is `i64Min`). -/
def zNegSafe (z : ZComplex) : Prop :=
  z.re.toInt ≠ i64MinInt ∧ z.im.toInt ≠ i64MinInt

/-- Powers of the 4th root of unity `i`, as exact Gaussian integers. -/
def powI (k : Nat) : Int × Int :=
  match k % 4 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

/-- Componentwise addition of exact Gaussian integers. -/
def addP (u v : Int × Int) : Int × Int := (u.1 + v.1, u.2 + v.2)

/-- Squared norm of an exact Gaussian integer. -/
def normSqP (u : Int × Int) : Int := u.1 * u.1 + u.2 * u.2

/-- Amplitude sum `∑_{j=0}^{3} i^{j*y}` for the period-4 QFT interference pattern
(`Q = 16`, period `4`, so `e^{2πi·4/16} = i`; the global phase `e^{2πi·x₀y/16}`
has unit modulus and is factored out). -/
def qftPeriod4Amp (y : Nat) : Int × Int :=
  addP (addP (powI 0) (powI y)) (addP (powI (2 * y)) (powI (3 * y)))

end QuantumVerified.ShorSpec

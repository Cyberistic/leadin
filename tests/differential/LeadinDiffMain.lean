import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import LeadinTrusted.OdinIR
import TinyQueryVerified.Stage0.Captured
import TinyQueryVerified.Stage1.SatArithCaptured
import TinyQueryVerified.Stage1.TinyBoundProfileCaptured
import TinyQueryVerified.Stage6.ScalarIRCaptured
import TinyQueryVerified.Stage3.ShardMaskCaptured
import TinyQueryVerified.Stage4.LikePrefixCaptured
import TinyQueryVerified.Stage4.ParquetVarintCaptured
import TinyQueryVerified.Stage5.SnappyCaptured
import TinyQueryVerified.Stage6.IEEE754Captured
import TinyQueryVerified.Stage7.IEEE754IRCaptured
import TinyQueryVerified.Stage8.CopyRunCaptured
import TinyQueryVerified.Stage8.LikePrefixIRCaptured

/-!
# LeadinDiffMain

Stage 9 differential harness (Lean side). Runs the exact same deterministic
case stream as `odin_diff_runner.odin` through the shallow captured Lean
semantics (`TinyQueryVerified.*Captured`) and prints canonical
`CASE <name> <output>` lines. For `splitmix64`, `hash_i64_key`,
`like_static_prefix`, and `f64_ieee_eq` every case is additionally checked
against the deep embedded semantics (`LeadinTrusted.evalIRProc` on
`splitmix64_ir` / `hash_i64_key_ir` / `like_static_prefix_ir` /
`f64_ieee_eq_ir`); any IR disagreement aborts with exit code 1 before
anything is printed, so a successful run proves shallow Lean == OdinIR.
`run_diff_tests.sh` then diffs this output against native Odin
(`-o:none` and `-o:speed`).
-/

open LeadinTrusted

/-! ## Shared helpers (mirrored in odin_diff_runner.odin) -/

def diffUnwrap {α : Type} (r : Result α) (ctx : String) : IO α :=
  match r with
  | .ok v => pure v
  | .ub m => throw (IO.userError s!"UB in {ctx}: {m}")

def diffBool01 (b : Bool) : Nat :=
  if b then 1 else 0

def diffHexDigit : Nat → Char
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | 9 => '9'
  | 10 => 'a'
  | 11 => 'b'
  | 12 => 'c'
  | 13 => 'd'
  | 14 => 'e'
  | _ => 'f'

def diffHexByte (b : UInt8) : String :=
  String.ofList [diffHexDigit (b.toNat / 16), diffHexDigit (b.toNat % 16)]

/-- Lowercase hex encoding; `-` for the empty byte string. -/
def diffHexBytes (a : Array UInt8) : String :=
  if a.size == 0 then "-"
  else a.foldl (fun acc b => acc ++ diffHexByte b) ""

/-- LCG: `s * 6364136223846793005 + 1442695040888963407` (mod 2^64).
The new state is also the drawn value. -/
def diffLcg (s : UInt64) : UInt64 :=
  s * 6364136223846793005 + 1442695040888963407

def diffI64Max : Int64 := Int64.ofInt ((2 ^ 63 : Int) - 1)

def diffI64Min : Int64 := Int64.ofInt (-(2 ^ 63 : Int))

def diffGenU64s : UInt64 → Nat → List UInt64
  | _, 0 => []
  | s, n + 1 =>
    let s1 := diffLcg s
    s1 :: diffGenU64s s1 n

/-- Draw `count` bytes (each `draw % 256`) onto `acc`. -/
def diffDrawBytes : UInt64 → Nat → Array UInt8 → (UInt64 × Array UInt8)
  | s, 0, acc => (s, acc)
  | s, n + 1, acc =>
    let s1 := diffLcg s
    diffDrawBytes s1 n (acc.push (UInt8.ofNat (s1 % 256).toNat))

def diffAlpha : Array UInt8 := #[97, 98, 99, 37, 95, 92, 255, 195, 169, 0, 122, 65]

/-- Draw `count` alphabet bytes (each `alpha[draw % 12]`) onto `acc`. -/
def diffDrawAlpha : UInt64 → Nat → Array UInt8 → (UInt64 × Array UInt8)
  | s, 0, acc => (s, acc)
  | s, n + 1, acc =>
    let s1 := diffLcg s
    diffDrawAlpha s1 n (acc.push (diffAlpha[(s1 % 12).toNat]!))

/-! ## IR agreement checks (deep OdinIR vs shallow captured) -/

def diffCheckU64Ir (ctx : String) (expected : UInt64)
    (r : Result (IRVal × SepHeap)) : IO Unit :=
  match r with
  | .ok (.vU64 v, _) =>
    if v == expected then pure ()
    else throw (IO.userError s!"IR mismatch in {ctx}: shallow={expected} ir={v}")
  | .ok _ => throw (IO.userError s!"IR mismatch in {ctx}: non-u64 IR result")
  | .ub m => throw (IO.userError s!"IR ub in {ctx}: {m}")

def diffCheckBoolIr (ctx : String) (expected : Bool)
    (r : Result (IRVal × SepHeap)) : IO Unit :=
  match r with
  | .ok (.vBool v, _) =>
    if v == expected then pure ()
    else throw (IO.userError s!"IR mismatch in {ctx}: shallow={expected} ir={v}")
  | .ok _ => throw (IO.userError s!"IR mismatch in {ctx}: non-bool IR result")
  | .ub m => throw (IO.userError s!"IR ub in {ctx}: {m}")

def diffCheckLikeIr (pat pfx : OdinString) (exact : Bool)
    (r : Result (IRVal × SepHeap)) : IO Unit :=
  match r with
  | .ok (.vTuple (.vSlice s) (.vBool b), _) =>
    if s == pfx && b == exact then pure ()
    else throw (IO.userError s!"IR mismatch in like_static_prefix for {diffHexBytes pat}")
  | .ok _ => throw (IO.userError "IR mismatch in like_static_prefix: bad IR result shape")
  | .ub m => throw (IO.userError s!"IR ub in like_static_prefix: {m}")

/-! ## 1. tri_and / tri_or / tri_not + ascii_fold -/

def diffTriVals : List TinyQueryVerified.Stage0.Captured.Tri :=
  [TinyQueryVerified.Stage0.Captured.Tri.FALSE,
   TinyQueryVerified.Stage0.Captured.Tri.UNKNOWN,
   TinyQueryVerified.Stage0.Captured.Tri.TRUE]

def diffTriCode : TinyQueryVerified.Stage0.Captured.Tri → Nat
  | .FALSE => 0
  | .UNKNOWN => 1
  | .TRUE => 2

def diffTriLines : IO (List String) := do
  let pairs := diffTriVals.flatMap (fun l => diffTriVals.map (fun r => (l, r)))
  let ands ← pairs.mapM (fun (l, r) => do
    let res ← diffUnwrap (TinyQueryVerified.Stage0.Captured.tri_and l r) "tri_and"
    pure s!"CASE tri_and {diffTriCode l}{diffTriCode r}={diffTriCode res}")
  let ors ← pairs.mapM (fun (l, r) => do
    let res ← diffUnwrap (TinyQueryVerified.Stage0.Captured.tri_or l r) "tri_or"
    pure s!"CASE tri_or {diffTriCode l}{diffTriCode r}={diffTriCode res}")
  let nots ← diffTriVals.mapM (fun t => do
    let res ← diffUnwrap (TinyQueryVerified.Stage0.Captured.tri_not t) "tri_not"
    pure s!"CASE tri_not {diffTriCode t}={diffTriCode res}")
  let folds ← (List.range 256).mapM (fun c => do
    let res ← diffUnwrap (TinyQueryVerified.Stage0.Captured.ascii_fold (UInt8.ofNat c)) "ascii_fold"
    pure s!"CASE ascii_fold {c}={res.toNat}")
  pure (ands ++ ors ++ nots ++ folds)

/-! ## 2. sat_add / sat_mul -/

def diffSatEdges : List Int64 :=
  [0, 1, -1, 2, -2, diffI64Max, diffI64Min, diffI64Max - 1, diffI64Min + 1,
   3037000499, -3037000499, 4294967296, -4294967296,
   4611686018427387904, -4611686018427387904]

def diffSatEdges2 : List Int64 :=
  [0, 1, -1, diffI64Max, diffI64Min]

def diffSatPairLines (a b : Int64) : IO (List String) := do
  let ra ← diffUnwrap (TinyQueryVerified.Stage1.SatArithCaptured.sat_add a b) "sat_add"
  let rm ← diffUnwrap (TinyQueryVerified.Stage1.SatArithCaptured.sat_mul a b) "sat_mul"
  pure [s!"CASE sat_add {a},{b}={ra}", s!"CASE sat_mul {a},{b}={rm}"]

def diffSatLcgLines : UInt64 → Nat → IO (List String)
  | _, 0 => pure []
  | s, n + 1 => do
    let s1 := diffLcg s
    let s2 := diffLcg s1
    let cur ← diffSatPairLines s1.toInt64 s2.toInt64
    let rest ← diffSatLcgLines s2 n
    pure (cur ++ rest)

def diffSatLines : IO (List String) := do
  let pairs := diffSatEdges.flatMap (fun a => diffSatEdges2.map (fun b => (a, b)))
  let nested ← pairs.mapM (fun (a, b) => diffSatPairLines a b)
  let lcg ← diffSatLcgLines 0x5A17B0B5C001D00D 50
  pure (nested.flatten ++ lcg)

/-! ## 3. splitmix64 / hash_i64_key (with OdinIR checks) -/

def diffSplitmixLines : IO (List String) := do
  let edges : List UInt64 :=
    [0, 1, 2, 0xFFFFFFFFFFFFFFFF, 0x8000000000000000,
     0x9E3779B97F4A7C15, 0xBF58476D1CE4E5B9, 12345,
     0xDEADBEEFCAFEBABE, 0x0123456789ABCDEF]
  let inputs := edges ++ diffGenU64s 0xA0761D6478BD642F 50
  inputs.mapM (fun x => do
    let r ← diffUnwrap (TinyQueryVerified.Stage1.TinyBoundProfileCaptured.splitmix64 x) "splitmix64"
    diffCheckU64Ir "splitmix64" r
      (evalIRProc TinyQueryVerified.Stage6.ScalarIRCaptured.splitmix64_ir [.vU64 x] SepHeap.empty)
    pure s!"CASE splitmix64 {x}={r}")

def diffHashLines : IO (List String) := do
  let edges : List Int64 :=
    [0, 1, -1, diffI64Max, diffI64Min, 2, -2,
     3037000499, -3037000499, 4611686018427387904]
  let inputs := edges ++ (diffGenU64s 0xE7037ED1A0B428DB 50).map UInt64.toInt64
  inputs.mapM (fun v => do
    let r ← diffUnwrap (TinyQueryVerified.Stage1.TinyBoundProfileCaptured.hash_i64_key v) "hash_i64_key"
    diffCheckU64Ir "hash_i64_key" r
      (evalIRProc TinyQueryVerified.Stage6.ScalarIRCaptured.hash_i64_key_ir [.vI64 v] SepHeap.empty)
    pure s!"CASE hash_i64_key {v}={r}")

/-! ## 4. shard_mask_set / shard_mask_rank -/

def diffDrawBits : UInt64 → Nat → (UInt64 × List Nat)
  | s, 0 => (s, [])
  | s, n + 1 =>
    let s1 := diffLcg s
    let (s2, rest) := diffDrawBits s1 n
    (s2, (s1 % 256).toNat :: rest)

def diffApplyBits : List Nat → Vector U64 4 → IO (Vector U64 4)
  | [], m => pure m
  | b :: bs, m => do
    let m' ← diffUnwrap
      (TinyQueryVerified.Stage3.ShardMaskCaptured.shard_mask_set (some m) (Int64.ofNat b))
      "shard_mask_set"
    match m' with
    | some mm => diffApplyBits bs mm
    | none => throw (IO.userError "shard_mask_set returned none")

def diffMaskWords (m : Vector U64 4) : String :=
  s!"{m.toArray[0]!}.{m.toArray[1]!}.{m.toArray[2]!}.{m.toArray[3]!}"

def diffBitsWords (bs : List Nat) : String :=
  String.intercalate "." (bs.map toString)

def diffShardLines : UInt64 → Nat → Nat → IO (List String)
  | _, _, 0 => pure []
  | s, idx, n + 1 => do
    let (s1, bits0) := diffDrawBits s 8
    let bits := if idx == 0 then [0, 63, 64, 127, 128, 191, 255, 255] else bits0
    let s2 := diffLcg s1
    let probe := if idx == 0 then 200 else (s2 % 256).toNat
    let mask ← diffApplyBits bits (Vector.replicate 4 (0 : UInt64))
    let rank ← diffUnwrap
      (TinyQueryVerified.Stage3.ShardMaskCaptured.shard_mask_rank mask (Int64.ofNat probe))
      "shard_mask_rank"
    let rest ← diffShardLines s2 (idx + 1) n
    pure (s!"CASE shard_mask_set {diffBitsWords bits}={diffMaskWords mask}"
      :: s!"CASE shard_mask_rank {diffMaskWords mask}-{probe}={rank.toInt}" :: rest)

/-! ## 5. like_static_prefix / next_utf8_prefix -/

def diffLikeCurated : List OdinString :=
  [#[],
   #[37],
   #[95],
   #[92],
   #[97, 98, 99],
   #[97, 98, 99, 37, 100, 101, 102],
   #[97, 98, 99, 95, 100, 101, 102],
   #[97, 98, 92, 37, 99],
   #[92, 37],
   #[37, 97, 98, 99],
   #[97, 37, 98, 95, 99, 92, 100],
   #[97, 255, 98],
   #[195, 169, 37],
   #[97, 0, 98],
   #[255, 255, 255, 255],
   #[97, 98, 255],
   #[97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 37, 120, 121, 122],
   #[65, 98, 67]]

def diffGenLike : UInt64 → Nat → (UInt64 × List OdinString)
  | s, 0 => (s, [])
  | s, n + 1 =>
    let s1 := diffLcg s
    let ln := (s1 % 12).toNat + 1
    let (s2, pat) := diffDrawAlpha s1 ln #[]
    let (s3, rest) := diffGenLike s2 n
    (s3, pat :: rest)

def diffLikePatterns : List OdinString :=
  diffLikeCurated ++ (diffGenLike 0x589965CC75374CC3 12).2

def diffLikeLines : IO (List String) :=
  diffLikePatterns.mapM (fun pat => do
    let (pfx, exact) ← diffUnwrap
      (TinyQueryVerified.Stage8.LikePrefixIRCaptured.like_static_prefix pat)
      "like_static_prefix"
    diffCheckLikeIr pat pfx exact
      (evalIRProc TinyQueryVerified.Stage8.LikePrefixIRCaptured.like_static_prefix_ir
        [.vSlice pat] SepHeap.empty)
    pure s!"CASE like_static_prefix {diffHexBytes pat}={diffHexBytes pfx},{diffBool01 exact}")

def diffNextUtf8Lines : IO (List String) :=
  diffLikePatterns.zipIdx.mapM (fun (pat, idx) => do
    let ln : Int := pat.size
    let bl0 : Int := if idx % 3 == 0 then ln + 1 else if idx % 3 == 1 then ln else ln - 1
    let bl : Nat := if bl0 < 0 then 0 else bl0.toNat
    let ((nxt, ok), _buf) ← diffUnwrap
      (TinyQueryVerified.Stage4.LikePrefixCaptured.next_utf8_prefix 1000 pat (Array.replicate bl 0))
      "next_utf8_prefix"
    pure s!"CASE next_utf8_prefix {diffHexBytes pat},{bl}={diffHexBytes nxt},{diffBool01 ok}")

/-! ## 6. uvarint + read_uvarint_at / read_zigzag_at -/

def diffVarintCurated : List OdinString :=
  [#[],
   #[0],
   #[1],
   #[127],
   #[128, 1],
   #[255, 1],
   #[255, 255, 3],
   #[255, 255, 255, 255, 255, 255, 255, 255, 255, 1],
   #[255, 255, 255, 255, 255, 255, 255, 255, 255, 127],
   #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255],
   #[128],
   #[128, 128, 128],
   #[160, 141, 157, 200, 6],
   #[0, 65, 66]]

def diffGenVarint : UInt64 → Nat → (UInt64 × List OdinString)
  | s, 0 => (s, [])
  | s, n + 1 =>
    let s1 := diffLcg s
    let ln := (s1 % 11).toNat
    let (s2, seq) := diffDrawBytes s1 ln #[]
    let (s3, rest) := diffGenVarint s2 n
    (s3, seq :: rest)

def diffVarintSeqs : List OdinString :=
  diffVarintCurated ++ (diffGenVarint 0x27D4EB2F165667C5 26).2

def diffUvarintLines : IO (List String) :=
  diffVarintSeqs.mapM (fun seq => do
    let (v, n) ← diffUnwrap (TinyQueryVerified.Stage4.ParquetVarintCaptured.uvarint seq) "uvarint"
    pure s!"CASE uvarint {diffHexBytes seq}={v},{n.toInt}")

def diffReadLines : IO (List String) := do
  let nested ← diffVarintSeqs.zipIdx.mapM (fun (seq, idx) => do
    let pos0 : Nat := if seq.size == 0 then 0 else idx % (seq.size + 1)
    let ((v, ok), pos1) ← diffUnwrap
      (TinyQueryVerified.Stage4.ParquetVarintCaptured.read_uvarint_at seq (some (Int64.ofNat pos0)))
      "read_uvarint_at"
    let pos1n ← match pos1 with
      | some p => pure p
      | none => throw (IO.userError "read_uvarint_at returned none pos")
    let ((zv, zok), pos2) ← diffUnwrap
      (TinyQueryVerified.Stage4.ParquetVarintCaptured.read_zigzag_at seq (some (Int64.ofNat pos0)))
      "read_zigzag_at"
    let pos2n ← match pos2 with
      | some p => pure p
      | none => throw (IO.userError "read_zigzag_at returned none pos")
    pure [s!"CASE read_uvarint_at {diffHexBytes seq}@{pos0}={v},{diffBool01 ok},{pos1n}",
          s!"CASE read_zigzag_at {diffHexBytes seq}@{pos0}={zv},{diffBool01 zok},{pos2n}"])
  pure nested.flatten

/-! ## 7. snappy copy_run / copy_literal -/

def diffBytePat (a b : Nat) : Array UInt8 :=
  (List.range 256).foldl (fun acc i => acc.push (UInt8.ofNat ((i * a + b) % 256))) #[]

def diffBlock0 (h : SepHeap) (ctx : String) : IO (Array UInt8) :=
  match h 0 with
  | some blk => pure blk
  | none => throw (IO.userError s!"{ctx}: missing block 0")

def diffCopyRunLines : IO (List String) :=
  (List.range 30).mapM (fun idx => do
    let off := (#[1, 2, 3, 4, 8, 16, 17, 32] : Array Nat)[idx % 8]!
    let n := (#[0, 1, 3, 7, 8, 9, 16, 17, 32, 40] : Array Nat)[idx % 10]!
    let h ← diffUnwrap
      (TinyQueryVerified.Stage8.CopyRunCaptured.copy_run
        (SepHeap.singleton 0 (diffBytePat 37 11)) ⟨0, 0⟩
        (128 : Int64) (Int64.ofNat off) (Int64.ofNat n) (256 : Int64))
      "copy_run"
    let blk ← diffBlock0 h "copy_run"
    pure s!"CASE copy_run {off},{n}={diffHexBytes blk}")

def diffCopyLiteralLines : IO (List String) :=
  (List.range 30).mapM (fun idx => do
    let n := (#[0, 1, 3, 7, 8, 9, 16, 17, 32, 40] : Array Nat)[idx % 10]!
    let si := (idx * 7) % 64
    let di := 64 + (idx * 11) % 64
    let wide : Bool := idx % 2 == 0
    let heap := SepHeap.union
      (SepHeap.singleton 0 (diffBytePat 29 3))
      (SepHeap.singleton 1 (diffBytePat 53 7))
    let h ← diffUnwrap
      (TinyQueryVerified.Stage5.SnappyCaptured.copy_literal 10000 heap ⟨0, 0⟩ ⟨1, 0⟩
        (Int64.ofNat di) (Int64.ofNat si) (Int64.ofNat n) wide)
      "copy_literal"
    let blk ← diffBlock0 h "copy_literal"
    pure s!"CASE copy_literal {di},{si},{n},{diffBool01 wide}={diffHexBytes blk}")

/-! ## 8. IEEE-754 bit-pattern procs (f64_ieee_eq with OdinIR check) -/

def diffF64Pats : Array UInt64 :=
  #[0x0000000000000000, 0x8000000000000000,
    0x7FF0000000000000, 0xFFF0000000000000,
    0x7FF8000000000000, 0x7FF4000000000000,
    0x7FF0000000000001, 0xFFF8000000000001,
    0x0000000000000001, 0x000FFFFFFFFFFFFF,
    0x0010000000000000, 0x8010000000000000,
    0x3FF0000000000000, 0xBFF0000000000000,
    0x4000000000000000, 0x7FEFFFFFFFFFFFFF,
    0xFFEFFFFFFFFFFFFF, 0x3FF0000000000001,
    0x4059000000000000, 0xC059000000000000]

def diffF64Inputs : List UInt64 :=
  diffF64Pats.toList ++ diffGenU64s 0x9FB21C651E98DF25 20

def diffF64IsNanLines : IO (List String) :=
  diffF64Inputs.mapM (fun x => do
    let r ← diffUnwrap (TinyQueryVerified.Stage6.IEEE754Captured.f64_is_nan x) "f64_is_nan"
    pure s!"CASE f64_is_nan {x}={diffBool01 r}")

def diffF64IsZeroLines : IO (List String) :=
  diffF64Inputs.mapM (fun x => do
    let r ← diffUnwrap (TinyQueryVerified.Stage6.IEEE754Captured.f64_is_zero x) "f64_is_zero"
    pure s!"CASE f64_is_zero {x}={diffBool01 r}")

def diffF64NegLines : IO (List String) :=
  diffF64Inputs.mapM (fun x => do
    let r ← diffUnwrap (TinyQueryVerified.Stage6.IEEE754Captured.f64_neg x) "f64_neg"
    pure s!"CASE f64_neg {x}={r}")

def diffGenEqPairs : UInt64 → Nat → List (UInt64 × UInt64)
  | _, 0 => []
  | s, n + 1 =>
    let s1 := diffLcg s
    let s2 := diffLcg s1
    (s1, s2) :: diffGenEqPairs s2 n

def diffF64EqPairs : List (UInt64 × UInt64) :=
  (List.range 20).map (fun i =>
    let a := diffF64Pats[i]!
    let b := if i == 4 || i == 7 then a else diffF64Pats[(3 * i + 1) % 20]!
    (a, b))
  ++ diffGenEqPairs 0xD1B54A32D192ED03 20

def diffF64EqLines : IO (List String) :=
  diffF64EqPairs.mapM (fun (a, b) => do
    let r ← diffUnwrap (TinyQueryVerified.Stage6.IEEE754Captured.f64_ieee_eq a b) "f64_ieee_eq"
    diffCheckBoolIr "f64_ieee_eq" r
      (evalIRProc TinyQueryVerified.Stage7.IEEE754IRCaptured.f64_ieee_eq_ir
        [.vU64 a, .vU64 b] SepHeap.empty)
    pure s!"CASE f64_ieee_eq {a},{b}={diffBool01 r}")

/-! ## Driver -/

def diffAllLines : IO (List String) := do
  let l1 ← diffTriLines
  let l2 ← diffSatLines
  let l3 ← diffSplitmixLines
  let l4 ← diffHashLines
  let l5 ← diffShardLines 0x8EB44A958F4C6D4B 0 30
  let l6 ← diffLikeLines
  let l7 ← diffNextUtf8Lines
  let l8 ← diffUvarintLines
  let l9 ← diffReadLines
  let l10 ← diffCopyRunLines
  let l11 ← diffCopyLiteralLines
  let l12 ← diffF64IsNanLines
  let l13 ← diffF64IsZeroLines
  let l14 ← diffF64NegLines
  let l15 ← diffF64EqLines
  pure (l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11
    ++ l12 ++ l13 ++ l14 ++ l15)

def main : IO UInt32 := do
  try
    let lines ← diffAllLines
    IO.println (String.intercalate "\n" lines)
    pure 0
  catch e =>
    IO.eprintln s!"LEADIN-DIFF FAILED: {e}"
    pure 1

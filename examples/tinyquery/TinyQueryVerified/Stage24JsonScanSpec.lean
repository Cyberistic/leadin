import LeadinTrusted.Semantics
import TinyQueryVerified.Stage24JsonScanCaptured

open LeadinTrusted
open TinyQueryVerified.Stage24JsonScanCaptured

namespace TinyQueryVerified.Stage24JsonScanSpec

/-- RFC 8259 JSON insignificant whitespace (`' '`, `'\t'`, `'\n'`, `'\r'`). -/
def isJsonWs (b : U8) : Bool :=
  b == (32 : U8) || b == (9 : U8) || b == (10 : U8) || b == (13 : U8)

/-- Reference `starts_object` over a byte list. -/
def startsObjectList : List U8 → Bool
  | [] => false
  | b :: bs => if isJsonWs b then startsObjectList bs else b == (123 : U8)

/-- Reference `starts_object` over `OdinString`. -/
def startsObjectSpec (src : OdinString) : Bool :=
  startsObjectList src.toList

/-- Reference `merge_shape`: bounded join-semilattice with bottom `.Empty` and top `.Mixed`. -/
def mergeShapeSpec (a b : Shape) : Shape :=
  if a == .Empty then b
  else if b == .Empty || a == b then a
  else .Mixed

/-- Reference `promote`: column type-promotion lattice returning `(kind, mixed)`. -/
def promoteSpec (kind next : eval_Kind) : eval_Kind × Bool :=
  if kind == .NULL then (next, false)
  else if next == .NULL || kind == next then (kind, false)
  else if (kind == .INT || kind == .FLOAT) && (next == .INT || next == .FLOAT) then (.FLOAT, false)
  else (kind, true)

/-- Pure state of the streaming JSON scanner `json.scan`. -/
structure ScanState where
  depth     : I64
  escaped   : Bool
  in_string : Bool
  sc        : Scan
  deriving DecidableEq, Repr

/-- Pure single-byte transition of `json.scan` at byte index `idx` (`Nat`), returning
    `Sum.inl sc` on early return or `Sum.inr nextState` to continue. -/
def scanStepSpec (limit stop_after : I64) (lines : Bool) (idx : Nat) (c : U8)
    (st : ScanState) : Sum Scan ScanState :=
  let record_level : I64 := if lines then (0 : I64) else (1 : I64)
  if st.in_string then
    let st' :=
      if st.escaped then { st with escaped := false }
      else if c == (92 : U8) then { st with escaped := true }
      else if c == (34 : U8) then { st with in_string := false }
      else st
    Sum.inr st'
  else
    let sc1 : Scan :=
      if st.depth == record_level then
        if c == (32 : U8) || c == (9 : U8) || c == (10 : U8) || c == (13 : U8) || c == (123 : U8) then
          st.sc
        else if c == (44 : U8) || c == (93 : U8) then
          if lines then { st.sc with stray := true } else st.sc
        else
          { st.sc with stray := true }
      else
        st.sc
    if c == (34 : U8) then
      Sum.inr { st with in_string := true, sc := sc1 }
    else if c == (91 : U8) || c == (123 : U8) then
      if c == (91 : U8) && st.depth == (0 : I64) then
        let sc2 := if lines then { sc1 with stray := true } else { sc1 with array := true }
        let depth' := st.depth + (1 : I64)
        if depth' > limit then
          Sum.inl { sc2 with pos := Int64.ofInt (idx : Int), deep := true }
        else
          Sum.inr { st with depth := depth', sc := sc2 }
      else if c == (123 : U8) && st.depth == (0 : I64) && !lines then
        Sum.inl sc1
      else
        let depth' := st.depth + (1 : I64)
        if depth' > limit then
          Sum.inl { sc1 with pos := Int64.ofInt (idx : Int), deep := true }
        else
          let sc2 :=
            if c == (123 : U8) && depth' == record_level + (1 : I64) && sc1.ends.size == 0 then
              { sc1 with first := Int64.ofInt (idx : Int) }
            else sc1
          Sum.inr { st with depth := depth', sc := sc2 }
    else if c == (125 : U8) then
      if st.depth == record_level + (1 : I64) then
        let sc2 := { sc1 with ends := sc1.ends.push (Int64.ofInt (idx : Int) + (1 : I64)) }
        if stop_after > (0 : I64) && Int64.ofInt (sc2.ends.size : Int) ≥ stop_after then
          Sum.inl sc2
        else
          let depth' := if st.depth > (0 : I64) then st.depth - (1 : I64) else st.depth
          Sum.inr { st with depth := depth', sc := sc2 }
      else
        let depth' := if st.depth > (0 : I64) then st.depth - (1 : I64) else st.depth
        Sum.inr { st with depth := depth', sc := sc1 }
    else if c == (93 : U8) then
      let depth' := if st.depth > (0 : I64) then st.depth - (1 : I64) else st.depth
      Sum.inr { st with depth := depth', sc := sc1 }
    else
      Sum.inr { st with sc := sc1 }

/-- Pure structural recursion modeling `json.scan` over a suffix of bytes starting at index `idx`. -/
def scanListSpec (limit stop_after : I64) (lines : Bool) : Nat → List U8 → ScanState → Scan
  | _, [], st => st.sc
  | idx, c :: cs, st =>
    match scanStepSpec limit stop_after lines idx c st with
    | Sum.inl sc => sc
    | Sum.inr st' => scanListSpec limit stop_after lines (idx + 1) cs st'

/-- Initial scanner state for `json.scan`. -/
def scanInitState (lines : Bool) : ScanState :=
  { depth := (0 : I64), escaped := false, in_string := false, sc := { ({} : Scan) with lines := lines } }

/-- Pure reference specification for `json.scan`. -/
def scanSpec (src : OdinString) (limit stop_after : I64) (lines : Bool) : Scan :=
  scanListSpec limit stop_after lines 0 src.toList (scanInitState lines)

/-- Pure reference specification for `json.nesting_exceeds`. -/
def nestingExceedsSpec (src : OdinString) (limit : I64) : I64 × Bool :=
  let sc := scanSpec src limit (0 : I64) true
  (sc.pos, sc.deep)

/-- Independent pure nesting-depth tracker (tracks only `(depth, in_string, escaped)` with
    no early-return bypass on `{` or `[` unless `depth + 1 > limit`). -/
def nestingDepthLoop (limit : I64) : Nat → List U8 → I64 → Bool → Bool → I64 × Bool
  | _, [], _, _, _ => ((0 : I64), false)
  | idx, c :: cs, depth, in_string, escaped =>
    if in_string then
      if escaped then nestingDepthLoop limit (idx + 1) cs depth true false
      else if c == (92 : U8) then nestingDepthLoop limit (idx + 1) cs depth true true
      else if c == (34 : U8) then nestingDepthLoop limit (idx + 1) cs depth false false
      else nestingDepthLoop limit (idx + 1) cs depth true false
    else if c == (34 : U8) then
      nestingDepthLoop limit (idx + 1) cs depth true false
    else if c == (91 : U8) || c == (123 : U8) then
      let depth' := depth + (1 : I64)
      if depth' > limit then (Int64.ofInt (idx : Int), true)
      else nestingDepthLoop limit (idx + 1) cs depth' false false
    else if c == (125 : U8) || c == (93 : U8) then
      let depth' := if depth > (0 : I64) then depth - (1 : I64) else depth
      nestingDepthLoop limit (idx + 1) cs depth' false false
    else
      nestingDepthLoop limit (idx + 1) cs depth false false

def nestingDepthSpec (src : OdinString) (limit : I64) : I64 × Bool :=
  nestingDepthLoop limit 0 src.toList (0 : I64) false false

/-! ## Concrete Witnesses & Real-Bug Inputs -/

-- Positive examples
/-- `[{"a":1},{"b":"x\"}"}]` (tests escaped quote + brace inside string). -/
def wValidArrayEsc : OdinString :=
  #[91, 123, 34, 97, 34, 58, 49, 125, 44, 123, 34, 98, 34, 58, 34, 120, 92, 34, 125, 34, 125, 93]

/-- `{"a":1}\n{"b":2}` (valid 2-line NDJSON). -/
def wValidNdjson : OdinString :=
  #[123, 34, 97, 34, 58, 49, 125, 10, 123, 34, 98, 34, 58, 50, 125]

/-- `[[[{}]]]` (depth 4 array; exceeds `limit = 2` at byte 2). -/
def wDeepArray : OdinString := #[91, 91, 91, 123, 125, 93, 93, 93]

/-- Fix witness: `{"a":"{{{{{}}\"{{{"}` (deep braces inside string with escaped quote, depth 1). -/
def wObjStringBraces : OdinString :=
  #[123, 34, 97, 34, 58, 34, 123, 123, 123, 123, 123, 125, 125, 92, 34, 123, 123, 123, 34, 125]

-- Fixed & remaining witnesses
/-- Fixed Bug 1: Deeply nested object `{{{{{}}}}}` now caught by `nesting_exceeds` with `limit = 1` at byte 1! -/
def wBugDeepObj : OdinString := #[123, 123, 123, 123, 123, 125, 125, 125, 125, 125]

/-- Bug 2a: UTF-8 BOM + `{}` (`\xEF\xBB\xBF{}`) rejected by `starts_object`. -/
def wBugBomObj : OdinString := #[239, 187, 191, 123, 125]

/-- Bug 2b: UTF-8 BOM + `[{}]` (`\xEF\xBB\xBF[{}]`) silently accepted by `scan` in array mode! -/
def wBugBomArr : OdinString := #[239, 187, 191, 91, 123, 125, 93]

/-- Bug 3a: Leading junk `"xyz[{}]"` silently accepted in array mode (`array=true, stray=false`)! -/
def wBugLeadJunk : OdinString := #[120, 121, 122, 91, 123, 125, 93]

/-- Bug 3b: Trailing junk `"[{}]xyz"` silently accepted in array mode (`array=true, stray=false`)! -/
def wBugTrailJunk : OdinString := #[91, 123, 125, 93, 120, 121, 122]

/-- Bug 3c: Two separate arrays `"[{}][{}]"` merged into one 2-record array! -/
def wBugTwoArrays : OdinString := #[91, 123, 125, 93, 91, 123, 125, 93]

/-- Bug 4a: Mismatched `"[{\"a\":[1}}]"` — `}` closes `[`, then `}` ends record! -/
def wBugMismatchClose : OdinString := #[91, 123, 34, 97, 34, 58, 91, 49, 125, 125, 93]

/-- Bug 4b: Mismatched `"[{]"` — `]` closes `{`, leaving `stray=false`! -/
def wBugMismatchBracket : OdinString := #[91, 123, 93]

/-- Bug 5a: Truncated string `"[{\"a\":\"cut"` silently accepted (`array=true, stray=false`)! -/
def wBugTruncStr : OdinString := #[91, 123, 34, 97, 34, 58, 34, 99, 117, 116]

/-- Bug 5b: Truncated second NDJSON record `"{\"a\":1}\n{\"b\":\"cut"` silently dropped (`stray=false, ends=[7]`)! -/
def wBugTruncNdjson : OdinString := #[123, 34, 97, 34, 58, 49, 125, 10, 123, 34, 98, 34, 58, 34, 99, 117, 116]

/-- Bug 6a: Unescaped RFC 8259 control char `\n` inside JSON string `"[{\"a\":\"x\ny\"}]"` silently accepted! -/
def wBugRawNewlineInStr : OdinString := #[91, 123, 34, 97, 34, 58, 34, 120, 10, 121, 34, 125, 93]

/-- Bug 6b: JSON5 line comment `"//c\n{}"` rejected by `starts_object` and flagged `stray=true`! -/
def wBugJson5Comment : OdinString := #[47, 47, 99, 10, 123, 125]

/-- Bug 7a: Missing comma between objects `"[{}{}]"` accepted in array mode (`stray=false, ends=[3,5]`)! -/
def wBugMissingComma : OdinString := #[91, 123, 125, 123, 125, 93]

/-- Bug 7b: Two objects on one line `"{}{}"` accepted in NDJSON mode (`stray=false, ends=[2,4]`)! -/
def wBugSameLineNdjson : OdinString := #[123, 125, 123, 125]

end TinyQueryVerified.Stage24JsonScanSpec

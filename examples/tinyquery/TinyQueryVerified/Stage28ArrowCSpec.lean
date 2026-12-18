import LeadinTrusted.Semantics
import TinyQueryVerified.Stage28ArrowCCaptured

open LeadinTrusted
open TinyQueryVerified.Stage28ArrowCCaptured

namespace TinyQueryVerified.Stage28ArrowCSpec

/-- Helper constructor for a leaf `Arrow_Schema` (no dictionary). -/
abbrev mkLeafSchema (fmt : Option OdinString) : Arrow_Schema :=
  Arrow_Schema.mk_none fmt none none (0 : I64) (0 : I64) () () ()

/-- Helper constructor for an `Arrow_Schema` with a given format and dictionary pointer. -/
abbrev mkDictSchema (fmt : Option OdinString) (dict : Option Arrow_Schema) : Arrow_Schema :=
  match dict with
  | none => Arrow_Schema.mk_none fmt none none (0 : I64) (0 : I64) () () ()
  | some d => Arrow_Schema.mk_some fmt none none (0 : I64) (0 : I64) () d () ()

/-- Error message `"arrow: missing schema format"`. -/
abbrev errMissingFormat : OdinString :=
  #[(97 : U8), 114, 114, 111, 119, 58, 32, 109, 105, 115, 115, 105, 110, 103, 32,
    115, 99, 104, 101, 109, 97, 32, 102, 111, 114, 109, 97, 116]

/-- Error message `"arrow: nested dictionary unsupported"`. -/
abbrev errNestedDict : OdinString :=
  #[(97 : U8), 114, 114, 111, 119, 58, 32, 110, 101, 115, 116, 101, 100, 32,
    100, 105, 99, 116, 105, 111, 110, 97, 114, 121, 32, 117, 110, 115, 117,
    112, 112, 111, 114, 116, 101, 100]

/-- Error prefix `"arrow: unsupported dictionary index format '"`. -/
abbrev errUnsupportedDictIdxPrefix : OdinString :=
  #[(97 : U8), 114, 114, 111, 119, 58, 32, 117, 110, 115, 117, 112, 112, 111, 114,
    116, 101, 100, 32, 100, 105, 99, 116, 105, 111, 110, 97, 114, 121, 32,
    105, 110, 100, 101, 120, 32, 102, 111, 114, 109, 97, 116, 32, 39]

/-- Error prefix `"arrow: unsupported format '"`. -/
abbrev errUnsupportedPrefix : OdinString :=
  #[(97 : U8), 114, 114, 111, 119, 58, 32, 117, 110, 115, 117, 112, 112, 111, 114,
    116, 101, 100, 32, 102, 111, 114, 109, 97, 116, 32, 39]

/-- Error suffix `"'"`. -/
abbrev errUnsupportedSuffix : OdinString := #[(39 : U8)]

/-- Exact Arrow C Data Interface format strings recognized by `arrow_c.odin:format_kind`. -/
abbrev wFmtInt8 : OdinString := #[(99 : U8)]              -- "c"
abbrev wFmtInt16 : OdinString := #[(115 : U8)]            -- "s"
abbrev wFmtInt32 : OdinString := #[(105 : U8)]            -- "i"
abbrev wFmtInt64 : OdinString := #[(108 : U8)]            -- "l"
abbrev wFmtUint8 : OdinString := #[(67 : U8)]             -- "C"
abbrev wFmtUint16 : OdinString := #[(83 : U8)]            -- "S"
abbrev wFmtUint32 : OdinString := #[(73 : U8)]            -- "I"
abbrev wFmtUint64 : OdinString := #[(76 : U8)]            -- "L"
abbrev wFmtDate32 : OdinString := #[(116 : U8), 100, 68]  -- "tdD"
abbrev wFmtDate64 : OdinString := #[(116 : U8), 100, 109] -- "tdm"
abbrev wFmtFloat32 : OdinString := #[(102 : U8)]          -- "f"
abbrev wFmtFloat64 : OdinString := #[(103 : U8)]          -- "g"
abbrev wFmtBool : OdinString := #[(98 : U8)]              -- "b"
abbrev wFmtUtf8 : OdinString := #[(117 : U8)]             -- "u"
abbrev wFmtLargeUtf8 : OdinString := #[(85 : U8)]         -- "U"
abbrev wFmtBinary : OdinString := #[(122 : U8)]           -- "z"
abbrev wFmtLargeBinary : OdinString := #[(90 : U8)]       -- "Z"
abbrev wFmtUtf8View : OdinString := #[(118 : U8), 117]    -- "vu"
abbrev wFmtBinView : OdinString := #[(118 : U8), 122]     -- "vz"
abbrev wFmtNull : OdinString := #[(110 : U8)]             -- "n"

/-- Additional concrete format witnesses for post-fix validation & golden-vector theorems. -/
abbrev wFmtEmpty : OdinString := #[]                                          -- ""
abbrev wFmtTsSec : OdinString := #[(116 : U8), 115, 115, 58]                  -- "tss:"
abbrev wFmtTsMilli : OdinString := #[(116 : U8), 115, 109, 58, 85, 84, 67]    -- "tsm:UTC"
abbrev wFmtTsValid : OdinString := #[(116 : U8), 115, 117, 58, 85, 84, 67]    -- "tsu:UTC"
abbrev wFmtTsNano : OdinString := #[(116 : U8), 115, 110, 58]                 -- "tsn:"
abbrev wFmtTsBare : OdinString := #[(116 : U8), 115]                          -- "ts"
abbrev wFmtTsBadUnit : OdinString := #[(116 : U8), 115, 88]                   -- "tsX"
abbrev wFmtTsBadUnitColon : OdinString := #[(116 : U8), 115, 88, 58]          -- "tsX:"
abbrev wFmtTsNoColon : OdinString := #[(116 : U8), 115, 115, 88]              -- "tssX"
abbrev wFmtTsBogus : OdinString := #[(116 : U8), 115, 95, 98, 111, 103, 117, 115] -- "ts_bogus"
abbrev wFmtTsNoUnit : OdinString := #[(116 : U8), 115, 58]                    -- "ts:"
abbrev wFmtBogus : OdinString := #[(98 : U8), 111, 103, 117, 115]             -- "bogus"
abbrev wFmtDecimal : OdinString := #[(100 : U8), 58, 49, 48, 44, 50]          -- "d:10,2"
abbrev wFmtFloat16 : OdinString := #[(101 : U8)]                              -- "e"
abbrev wFmtTime32s : OdinString := #[(116 : U8), 116, 115]                    -- "tts"
abbrev wFmtDurationS : OdinString := #[(116 : U8), 68, 115]                   -- "tDs"
abbrev wFmtIntervalM : OdinString := #[(116 : U8), 105, 77]                   -- "tiM"
abbrev wFmtFixedBin16 : OdinString := #[(119 : U8), 58, 49, 54]               -- "w:16"
abbrev wFmtUpperG : OdinString := #[(71 : U8)]                                -- "G"
abbrev wFmtUpperB : OdinString := #[(66 : U8)]                                -- "B"
abbrev wFmtUpperN : OdinString := #[(78 : U8)]                                -- "N"
abbrev wFmtUpperTs : OdinString := #[(84 : U8), 83, 115, 58]                  -- "TSs:"
abbrev wFmtInt64NulJunk : OdinString := #[(108 : U8), 0, 120, 121, 122]       -- "l\0xyz"

/-- Byte-array has no embedded NUL (`0x00`) bytes. -/
def noNulBytes (s : OdinString) : Prop :=
  ∀ i (hi : i < s.size), s[i]'hi ≠ (0 : U8)

/-- Strict Arrow C Data Interface timestamp format validator (`tss:`, `tsm:`, `tsu:`, `tsn:`). -/
def isTimestampFormatSpec (f : OdinString) : Bool :=
  if h : 4 ≤ f.size then
    f[0]'(by omega) == (116 : U8) &&
    f[1]'(by omega) == (115 : U8) &&
    f[3]'(by omega) == (58 : U8) &&
    (f[2]'(by omega) == (115 : U8) || f[2]'(by omega) == (109 : U8) ||
     f[2]'(by omega) == (117 : U8) || f[2]'(by omega) == (110 : U8))
  else false

/-- Valid Arrow C Data Interface dictionary index integer format (`c`/`C`/`s`/`S`/`i`/`I`/`l`/`L`). -/
def isDictIndexFormatSpec (f : OdinString) : Bool :=
  f == wFmtInt8 || f == wFmtUint8 || f == wFmtInt16 || f == wFmtUint16 ||
  f == wFmtInt32 || f == wFmtUint32 || f == wFmtInt64 || f == wFmtUint64

/-- Pure classification of a decoded Odin leaf format string `f`. -/
def classifyFormatStr (f : OdinString) : eval_Kind × OdinString :=
  if f == wFmtInt64 || f == wFmtInt32 || f == wFmtInt16 || f == wFmtInt8 ||
     f == wFmtUint64 || f == wFmtUint32 || f == wFmtUint16 || f == wFmtUint8 ||
     f == wFmtDate32 || f == wFmtDate64 then
    (eval_Kind.INT, #[])
  else if f == wFmtFloat64 || f == wFmtFloat32 then
    (eval_Kind.FLOAT, #[])
  else if f == wFmtBool then
    (eval_Kind.BOOL, #[])
  else if f == wFmtUtf8 || f == wFmtLargeUtf8 || f == wFmtBinary ||
          f == wFmtLargeBinary || f == wFmtUtf8View || f == wFmtBinView then
    (eval_Kind.STRING, #[])
  else if f == wFmtNull then
    (eval_Kind.NULL, #[])
  else if isTimestampFormatSpec f then
    (eval_Kind.INT, #[])
  else
    (eval_Kind.NULL, errUnsupportedPrefix ++ f ++ errUnsupportedSuffix)

/-- Predicate stating whether a leaf format string `f` is accepted without error by `format_kind`. -/
def isAcceptedFormatStr (f : OdinString) : Prop :=
  f = wFmtInt64 ∨ f = wFmtInt32 ∨ f = wFmtInt16 ∨ f = wFmtInt8 ∨
  f = wFmtUint64 ∨ f = wFmtUint32 ∨ f = wFmtUint16 ∨ f = wFmtUint8 ∨
  f = wFmtDate32 ∨ f = wFmtDate64 ∨
  f = wFmtFloat64 ∨ f = wFmtFloat32 ∨
  f = wFmtBool ∨
  f = wFmtUtf8 ∨ f = wFmtLargeUtf8 ∨ f = wFmtBinary ∨
  f = wFmtLargeBinary ∨ f = wFmtUtf8View ∨ f = wFmtBinView ∨
  f = wFmtNull ∨
  (∃ h : 4 ≤ f.size,
    f[0]'(by omega) = (116 : U8) ∧ f[1]'(by omega) = (115 : U8) ∧ f[3]'(by omega) = (58 : U8) ∧
    (f[2]'(by omega) = (115 : U8) ∨ f[2]'(by omega) = (109 : U8) ∨
     f[2]'(by omega) = (117 : U8) ∨ f[2]'(by omega) = (110 : U8)))

/-- Maximum byte length of the format string(s) inspected by `format_kind` (outer + optional 1-level dict). -/
def formatKindActiveLenAux : Arrow_Schema → Nat
  | .mk_none none _ _ _ _ _ _ _ => 0
  | .mk_none (some bs) _ _ _ _ _ _ _ => bs.size
  | .mk_some none _ _ _ _ _ _ _ _ => 0
  | .mk_some (some bs) _ _ _ _ _ d _ _ =>
    match d with
    | .mk_none none _ _ _ _ _ _ _ => bs.size
    | .mk_none (some dbs) _ _ _ _ _ _ _ => max bs.size dbs.size
    | .mk_some _ _ _ _ _ _ _ _ _ => bs.size

def formatKindActiveLen : Option Arrow_Schema → Nat
  | none => 0
  | some s => formatKindActiveLenAux s

/-- Exact fuel-free total specification of `arrow_c.odin:format_kind` (with strict timestamp,
    dictionary index format, and single-level dictionary validation). -/
def formatKindTotalSpecAux : Arrow_Schema → eval_Kind × OdinString
  | .mk_none none _ _ _ _ _ _ _ => (eval_Kind.NULL, errMissingFormat)
  | .mk_none (some bs) _ _ _ _ _ _ _ => classifyFormatStr (odinCStringToString (some bs))
  | .mk_some none _ _ _ _ _ _ _ _ => (eval_Kind.NULL, errMissingFormat)
  | .mk_some (some bs) _ _ _ _ _ d _ _ =>
    let idxFmt := odinCStringToString (some bs)
    if isDictIndexFormatSpec idxFmt then
      match d with
      | .mk_none none _ _ _ _ _ _ _ => (eval_Kind.NULL, errMissingFormat)
      | .mk_none (some dbs) _ _ _ _ _ _ _ => classifyFormatStr (odinCStringToString (some dbs))
      | .mk_some none _ _ _ _ _ _ _ _ => (eval_Kind.NULL, errMissingFormat)
      | .mk_some (some _) _ _ _ _ _ _ _ _ => (eval_Kind.NULL, errNestedDict)
    else
      (eval_Kind.NULL, errUnsupportedDictIdxPrefix ++ idxFmt ++ errUnsupportedSuffix)

def formatKindTotalSpec : Option Arrow_Schema → eval_Kind × OdinString
  | none => (eval_Kind.NULL, errMissingFormat)
  | some s => formatKindTotalSpecAux s

/-- Exact reference specification of `arrow_c.odin:kind_arrow_format`. -/
def kindArrowFormatSpec : eval_Kind → Option OdinString
  | .INT    => some wFmtInt64
  | .FLOAT  => some wFmtFloat64
  | .BOOL   => some wFmtBool
  | .STRING => some wFmtUtf8
  | .NULL   => some wFmtNull

/-- Exact pure bitmap bit-set specification for `arrow_c.odin:set_bit`. -/
def setBitSpec (bytes : OdinSlice U8) (idx : Nat) (h : idx / 8 < bytes.size) : OdinSlice U8 :=
  bytes.set (idx / 8) (bytes[idx / 8]'h ||| ((1 : U8) <<< UInt8.ofNat (idx % 8))) h

/-- Concrete bitmap witness `#[0, 0]` for `set_bit` golden vectors. -/
abbrev wBitmap2 : OdinSlice U8 := #[(0 : U8), (0 : U8)]
abbrev wBitmap1 : OdinSlice U8 := #[(0 : U8)]

end TinyQueryVerified.Stage28ArrowCSpec

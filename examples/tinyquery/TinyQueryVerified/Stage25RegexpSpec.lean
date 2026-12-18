import LeadinTrusted.Semantics
import TinyQueryVerified.Stage25RegexpCaptured

open LeadinTrusted

namespace TinyQueryVerified.Stage25RegexpSpec

abbrev ByteSet := Vector U64 4

def emptyByteSet : ByteSet := Vector.replicate 4 (0 : U64)

/-! ### 1. Byte-set & ASCII Case-Folding Specifications -/

def bsetHasSpec (bs : ByteSet) (b : U8) : Bool :=
  let wi := b.toNat / 64
  if h : wi < 4 then
    ((bs[wi]'h &&& ((1 : U64) <<< (UInt64.ofNat (b.toNat % 64)))) != (0 : U64))
  else
    false

def bsetSetSpec (bs : ByteSet) (b : U8) : ByteSet :=
  let wi := b.toNat / 64
  if h : wi < 4 then
    bs.set wi (bs[wi]'h ||| ((1 : U64) <<< (UInt64.ofNat (b.toNat % 64)))) h
  else
    bs

def bsetInvertSpec (bs : ByteSet) : ByteSet :=
  #v[~~~bs[0], ~~~bs[1], ~~~bs[2], ~~~bs[3]]

def bsetOrSpec (a b : ByteSet) : ByteSet :=
  #v[a[0] ||| b[0], a[1] ||| b[1], a[2] ||| b[2], a[3] ||| b[3]]

def bsetHasHighSpec (bs : ByteSet) : Bool :=
  (bs[2] ||| bs[3]) != (0 : U64)

def bsetDisjointSpec (a b : ByteSet) : Bool :=
  (((a[0] &&& b[0]) ||| (a[1] &&& b[1])) ||| (a[2] &&& b[2]) ||| (a[3] &&& b[3])) == (0 : U64)

def bsetSetRangeSpec (bs : ByteSet) (lo hi : Nat) : ByteSet :=
  if lo ≤ hi then
    let rec go (cur rem : Nat) (acc : ByteSet) : ByteSet :=
      match rem with
      | 0 => acc
      | k + 1 => go (cur + 1) k (bsetSetSpec acc (UInt8.ofNat cur))
    go lo (hi - lo + 1) bs
  else
    bs

def asciiFoldSpec (c : U8) : U8 :=
  if (65 : U8) ≤ c && c ≤ (90 : U8) then c + (32 : U8) else c

def fastLitByteSpec (b : U8) (ci : Bool) : U8 :=
  if ci then asciiFoldSpec b else b

def bsetFoldCiBit (bs : ByteSet) (b : U8) : Bool :=
  if (97 : U8) ≤ b && b ≤ (122 : U8) then
    bsetHasSpec bs b || bsetHasSpec bs (b - (32 : U8))
  else if (65 : U8) ≤ b && b ≤ (90 : U8) then
    bsetHasSpec bs b || bsetHasSpec bs (b + (32 : U8))
  else
    bsetHasSpec bs b

def bsetFoldCiGo (cur rem : Nat) (bs : ByteSet) : ByteSet :=
  match rem with
  | 0 => bs
  | k + 1 =>
    let c := UInt8.ofNat cur
    let u := c - (32 : U8)
    let bs' :=
      if bsetHasSpec bs c || bsetHasSpec bs u then
        bsetSetSpec (bsetSetSpec bs c) u
      else
        bs
    bsetFoldCiGo (cur + 1) k bs'

def bsetFoldCiSpec (bs : ByteSet) : ByteSet :=
  bsetFoldCiGo 97 26 bs

/-! ### 2. Classifier & Shorthand Specifications -/

def isMetaSpec (b : U8) : Bool :=
  b == 46 || b == 43 || b == 63 || b == 42 || b == 92 || b == 94 || b == 36 ||
  b == 40 || b == 41 || b == 91 || b == 93 || b == 123 || b == 125 || b == 124

def isEscapedLitSpec (b : U8) : Bool :=
  b == 46 || b == 47 || b == 45 || b == 43 || b == 63 || b == 42 || b == 92 ||
  b == 94 || b == 36 || b == 40 || b == 41 || b == 91 || b == 93 || b == 123 ||
  b == 125 || b == 124

def isDigitByte (b : U8) : Bool := (48 : U8) ≤ b && b ≤ (57 : U8)

def isWordByte (b : U8) : Bool :=
  isDigitByte b || ((65 : U8) ≤ b && b ≤ (90 : U8)) ||
  ((97 : U8) ≤ b && b ≤ (122 : U8)) || b == (95 : U8)

def isSpaceByte (b : U8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13 || b == 12 || b == 11

def isShorthandEsc (esc : U8) : Bool :=
  esc == 100 || esc == 68 || esc == 119 || esc == 87 || esc == 115 || esc == 83

def shorthandByteSpec (esc b : U8) : Bool :=
  if esc == 100 then isDigitByte b
  else if esc == 68 then !isDigitByte b
  else if esc == 119 then isWordByte b
  else if esc == 87 then !isWordByte b
  else if esc == 115 then isSpaceByte b
  else if esc == 83 then !isSpaceByte b
  else false

def digitByteSet : ByteSet := bsetSetRangeSpec emptyByteSet 48 57

def wordByteSet : ByteSet :=
  bsetSetSpec
    (bsetSetRangeSpec (bsetSetRangeSpec (bsetSetRangeSpec emptyByteSet 48 57) 65 90) 97 122)
    (95 : U8)

def spaceByteSet : ByteSet :=
  bsetSetSpec (bsetSetSpec (bsetSetSpec (bsetSetSpec (bsetSetSpec (bsetSetSpec emptyByteSet 32) 9) 10) 13) 12) 11

def shorthandSetSpec (esc : U8) : ByteSet :=
  if esc == 100 then digitByteSet
  else if esc == 68 then bsetInvertSpec digitByteSet
  else if esc == 119 then wordByteSet
  else if esc == 87 then bsetInvertSpec wordByteSet
  else if esc == 115 then spaceByteSet
  else if esc == 83 then bsetInvertSpec spaceByteSet
  else emptyByteSet

def bsetAddShorthandSpec (bs : ByteSet) (esc : U8) : ByteSet :=
  if isShorthandEsc esc then bsetOrSpec bs (shorthandSetSpec esc) else bs

/-! ### 3. UTF-8 Byte-Set Stepper Specification (`bset_step`) -/

def utf8WidthSpec (b : U8) : Int64 :=
  if b ≥ (240 : U8) then 4
  else if b ≥ (224 : U8) then 3
  else if b ≥ (192 : U8) then 2
  else 1

def bsetStepSpec (cls : ByteSet) (s : OdinString) (p : I64) : I64 :=
  if h : 0 ≤ p.toInt ∧ p.toInt < s.size then
    let b := s[p.toInt.toNat]'(by omega)
    if b < (128 : U8) then
      if bsetHasSpec cls b then 1 else 0
    else if !bsetHasHighSpec cls then
      0
    else
      let w := utf8WidthSpec b
      if p.toInt + w.toInt ≤ s.size then w else 1
  else
    0

def allExceptNewlineSet : ByteSet :=
  bsetInvertSpec (bsetSetSpec emptyByteSet (10 : U8))

/-! ### 4. Brace Quantifier Parser Specification (`parse_brace_quant`) -/

def parseDigitsGo (pat : OdinString) (j acc dig : Nat) : Nat → Option (Nat × Nat × Nat)
  | 0 => some (j, acc, dig)
  | rem + 1 =>
    if h : j < pat.size then
      let c := pat[j]'h
      if (48 : U8) ≤ c && c ≤ (57 : U8) then
        let acc' := acc * 10 + (c - (48 : U8)).toNat
        if acc' > 254 then none
        else parseDigitsGo pat (j + 1) acc' (dig + 1) rem
      else
        some (j, acc, dig)
    else
      some (j, acc, dig)

def parseDigitsAux (pat : OdinString) (j acc dig : Nat) : Option (Nat × Nat × Nat) :=
  parseDigitsGo pat j acc dig (pat.size - j)

def parseBraceQuantSpec (pat : OdinString) (idx : I64) : (U8 × U8 × Bool) × Option I64 :=
  if idx.toInt < 0 then
    ((0, 0, false), some idx)
  else
    let j0 := idx.toInt.toNat
    if h0 : j0 < pat.size then
      if pat[j0]'h0 != (123 : U8) then
        ((0, 0, false), some idx)
      else
        match parseDigitsAux pat (j0 + 1) 0 0 with
        | none => ((0, 0, false), some idx)
        | some (j1, m, mDig) =>
          if h1 : j1 < pat.size then
            let c1 := pat[j1]'h1
            if c1 == (125 : U8) then
              if mDig == 0 || m == 0 then
                ((0, 0, false), some idx)
              else
                let j2 := j1 + 1
                if h2 : j2 < pat.size then
                  if pat[j2]'h2 == (63 : U8) then ((0, 0, false), some idx)
                  else ((UInt8.ofNat m, UInt8.ofNat m, true), some (Int64.ofInt j2))
                else
                  ((UInt8.ofNat m, UInt8.ofNat m, true), some (Int64.ofInt j2))
            else if c1 != (44 : U8) then
              ((0, 0, false), some idx)
            else
              let j2 := j1 + 1
              if h2 : j2 < pat.size then
                if pat[j2]'h2 == (125 : U8) then
                  if mDig == 0 then
                    ((0, 0, false), some idx)
                  else
                    let j3 := j2 + 1
                    if h3 : j3 < pat.size then
                      if pat[j3]'h3 == (63 : U8) then ((0, 0, false), some idx)
                      else ((UInt8.ofNat m, 255, true), some (Int64.ofInt j3))
                    else
                      ((UInt8.ofNat m, 255, true), some (Int64.ofInt j3))
                else
                  match parseDigitsAux pat j2 0 0 with
                  | none => ((0, 0, false), some idx)
                  | some (j3, n, nDig) =>
                    if h3 : j3 < pat.size then
                      if nDig == 0 || n == 0 || n < m || pat[j3]'h3 != (125 : U8) then
                        ((0, 0, false), some idx)
                      else
                        let j4 := j3 + 1
                        if h4 : j4 < pat.size then
                          if pat[j4]'h4 == (63 : U8) then ((0, 0, false), some idx)
                          else ((UInt8.ofNat m, UInt8.ofNat n, true), some (Int64.ofInt j4))
                        else
                          ((UInt8.ofNat m, UInt8.ofNat n, true), some (Int64.ofInt j4))
                    else
                      ((0, 0, false), some idx)
              else
                ((0, 0, false), some idx)
          else
            ((0, 0, false), some idx)
    else
      ((0, 0, false), some idx)

/-! ### 5. Bracket Class Parser Specification (`parse_bracket_class`) -/

def parseBracketStep (pat : OdinString) (idx : I64) (neg : Bool)
    (j : Nat) (empty : Bool) (bs : ByteSet) :
    Sum ((ByteSet × Bool) × Option I64) (Nat × ByteSet) :=
  if h : j < pat.size then
    let cj := pat[j]'h
    if cj == (93 : U8) && !empty then
      let bs' := if neg then bsetInvertSpec bs else bs
      .inl ((bs', true), some (Int64.ofInt (j + 1)))
    else if cj == (92 : U8) then
      if h1 : j + 1 < pat.size then
        let eb := pat[j + 1]'h1
        if isShorthandEsc eb then
          .inr (j + 2, bsetAddShorthandSpec bs eb)
        else if !isEscapedLitSpec eb then
          .inl ((bs, false), some idx)
        else
          let j' := j + 2
          if h2 : j' + 1 < pat.size then
            if pat[j']'(by omega) == (45 : U8) && pat[j' + 1]'h2 != (93 : U8) then
              let j3 := j' + 1
              let b2Raw := pat[j3]'h2
              if b2Raw == (92 : U8) then
                if h3 : j3 + 1 < pat.size then
                  let b2 := pat[j3 + 1]'h3
                  if !isEscapedLitSpec b2 then
                    .inl ((bs, false), some idx)
                  else if eb > b2 then
                    .inl ((bs, false), some idx)
                  else
                    .inr (j3 + 2, bsetSetRangeSpec bs eb.toNat b2.toNat)
                else
                  .inl ((bs, false), some idx)
              else if eb > b2Raw then
                .inl ((bs, false), some idx)
              else
                .inr (j3 + 1, bsetSetRangeSpec bs eb.toNat b2Raw.toNat)
            else
              .inr (j', bsetSetSpec bs eb)
          else
            .inr (j', bsetSetSpec bs eb)
      else
        .inl ((bs, false), some idx)
    else
      let b1 := cj
      let j' := j + 1
      if h2 : j' + 1 < pat.size then
        if pat[j']'(by omega) == (45 : U8) && pat[j' + 1]'h2 != (93 : U8) then
          let j3 := j' + 1
          let b2Raw := pat[j3]'h2
          if b2Raw == (92 : U8) then
            if h3 : j3 + 1 < pat.size then
              let b2 := pat[j3 + 1]'h3
              if !isEscapedLitSpec b2 then
                .inl ((bs, false), some idx)
              else if b1 > b2 then
                .inl ((bs, false), some idx)
              else
                .inr (j3 + 2, bsetSetRangeSpec bs b1.toNat b2.toNat)
            else
              .inl ((bs, false), some idx)
          else if b1 > b2Raw then
            .inl ((bs, false), some idx)
          else
            .inr (j3 + 1, bsetSetRangeSpec bs b1.toNat b2Raw.toNat)
        else
          .inr (j', bsetSetSpec bs b1)
      else
        .inr (j', bsetSetSpec bs b1)
  else
    .inl ((bs, false), some idx)

def parseBracketLoopGo (pat : OdinString) (idx : I64) (neg : Bool)
    (j : Nat) (empty : Bool) (bs : ByteSet) : Nat → (ByteSet × Bool) × Option I64
  | 0 => ((bs, false), some idx)
  | rem + 1 =>
    match parseBracketStep pat idx neg j empty bs with
    | .inl res => res
    | .inr (j', bs') => parseBracketLoopGo pat idx neg j' false bs' rem

def parseBracketLoopSpec (pat : OdinString) (idx : I64) (neg : Bool)
    (j : Nat) (empty : Bool) (bs : ByteSet) : (ByteSet × Bool) × Option I64 :=
  parseBracketLoopGo pat idx neg j empty bs (pat.size - j)

def parseBracketClassSpec (pat : OdinString) (idx : I64) : (ByteSet × Bool) × Option I64 :=
  let j0 := idx.toInt.toNat
  if h0 : j0 < pat.size then
    if pat[j0]'h0 != (91 : U8) then
      ((emptyByteSet, false), some idx)
    else
      let j1 := j0 + 1
      if h1 : j1 < pat.size then
        if pat[j1]'h1 == (94 : U8) then
          parseBracketLoopSpec pat idx true (j1 + 1) true emptyByteSet
        else
          parseBracketLoopSpec pat idx false j1 true emptyByteSet
      else
        parseBracketLoopSpec pat idx false j1 true emptyByteSet
  else
    ((emptyByteSet, false), some idx)

/-! ### 6. Replacement Template Specifications (`re_write_repl_caps`, `re_write_repl`, `full_match_repl`) -/

def capSliceSpec (s : OdinString) (p : Vector I64 2) : OdinString :=
  let lo := p[0].toInt
  let hi := p[1].toInt
  if 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ s.size then
    s.extract lo.toNat hi.toNat
  else
    #[]

def replCapsLoopGo (repl s : OdinString) (caps : OdinSlice (Vector I64 2)) (nCaps : I64)
    (i : Nat) (acc : OdinString) : Nat → OdinString
  | 0 => acc
  | rem + 1 =>
    if h : i < repl.size then
      let ci := repl[i]'h
      if h1 : (ci == 92 || ci == 36) ∧ i + 1 < repl.size then
        let nx := repl[i + 1]'h1.2
        if (48 : U8) ≤ nx && nx ≤ (57 : U8) then
          let gid := (nx - (48 : U8)).toNat
          let acc' :=
            if hg : (gid : Int) < nCaps.toInt ∧ gid < caps.size then
              acc ++ capSliceSpec s (caps[gid]'hg.2)
            else
              acc
          replCapsLoopGo repl s caps nCaps (i + 2) acc' rem
        else if ci == 92 && nx == 92 then
          replCapsLoopGo repl s caps nCaps (i + 2) (acc.push 92) rem
        else
          replCapsLoopGo repl s caps nCaps (i + 1) (acc.push ci) rem
      else
        replCapsLoopGo repl s caps nCaps (i + 1) (acc.push ci) rem
    else
      acc

def replCapsLoopSpec (repl s : OdinString) (caps : OdinSlice (Vector I64 2)) (nCaps : I64)
    (i : Nat) (acc : OdinString) : OdinString :=
  replCapsLoopGo repl s caps nCaps i acc (repl.size - i)

def replCapsSpec (repl s : OdinString) (caps : OdinSlice (Vector I64 2)) (nCaps : I64) : OdinString :=
  replCapsLoopSpec repl s caps nCaps 0 #[]

def replGroupsLoopGo (repl : OdinString) (groups : OdinSlice OdinString)
    (i : Nat) (acc : OdinString) : Nat → OdinString
  | 0 => acc
  | rem + 1 =>
    if h : i < repl.size then
      let ci := repl[i]'h
      if h1 : (ci == 92 || ci == 36) ∧ i + 1 < repl.size then
        let nx := repl[i + 1]'h1.2
        if (48 : U8) ≤ nx && nx ≤ (57 : U8) then
          let gid := (nx - (48 : U8)).toNat
          let acc' :=
            if hg : gid < groups.size then
              acc ++ groups[gid]'hg
            else
              acc
          replGroupsLoopGo repl groups (i + 2) acc' rem
        else if ci == 92 && nx == 92 then
          replGroupsLoopGo repl groups (i + 2) (acc.push 92) rem
        else
          replGroupsLoopGo repl groups (i + 1) (acc.push ci) rem
      else
        replGroupsLoopGo repl groups (i + 1) (acc.push ci) rem
    else
      acc

def replGroupsLoopSpec (repl : OdinString) (groups : OdinSlice OdinString)
    (i : Nat) (acc : OdinString) : OdinString :=
  replGroupsLoopGo repl groups i acc (repl.size - i)

def replGroupsSpec (repl : OdinString) (groups : OdinSlice OdinString) : OdinString :=
  replGroupsLoopSpec repl groups 0 #[]

def hasBackslashOrDollar (repl : OdinString) : Bool :=
  repl.toList.any (fun b => b == 92 || b == 36)

def fullMatchReplSpec (repl s : OdinString) (caps : OdinSlice (Vector I64 2)) (nCaps : I64) :
    OdinString × Bool :=
  if h2 : repl.size = 2 then
    let c0 := repl[0]'(by omega)
    let c1 := repl[1]'(by omega)
    if (c0 == 92 || c0 == 36) && (48 : U8) ≤ c1 && c1 ≤ (57 : U8) then
      let gid := (c1 - (48 : U8)).toNat
      if hg : (gid : Int) < nCaps.toInt ∧ gid < caps.size then
        (capSliceSpec s (caps[gid]'hg.2), true)
      else
        (#[], true)
    else if !hasBackslashOrDollar repl then
      (repl, true)
    else
      (#[], false)
  else if !hasBackslashOrDollar repl then
    (repl, true)
  else
    (#[], false)

/-! ### 7. Concrete Witnesses for Valid Cases & Discovered Real Bugs -/

-- UTF-8 stepper witnesses
def wUtf8EAcute : OdinString := #[0xC3, 0xA9]
def wUtf8Trunc2 : OdinString := #[0xC3]
def wUtf8Trunc3 : OdinString := #[0xE2, 0x82]
def wUtf8Trunc4 : OdinString := #[0xF0, 0x9F, 0x98]
def wUtf8InvalidLeadAscii : OdinString := #[0xFF, 97, 98, 99]
def wUtf8InvalidE0Newlines : OdinString := #[0xE0, 10, 10]

-- Brace quantifier witnesses
/-- `"{3}"` -/
def wBraceExact3 : OdinString := #[123, 51, 125]
/-- `"{0,}"` -/
def wBraceAtLeast0 : OdinString := #[123, 48, 44, 125]
/-- `"{2,}"` -/
def wBraceAtLeast2 : OdinString := #[123, 50, 44, 125]
/-- `"{1,4}"` -/
def wBraceRange14 : OdinString := #[123, 49, 44, 52, 125]
/-- `"{0,3}"` -/
def wBraceRange03 : OdinString := #[123, 48, 44, 51, 125]
/-- `"{254}"` -/
def wBraceMax254 : OdinString := #[123, 50, 53, 52, 125]
/-- `"{0,254}"` -/
def wBraceRange0254 : OdinString := #[123, 48, 44, 50, 53, 52, 125]
/-- `"{0003}"` -/
def wBraceLeadingZero : OdinString := #[123, 48, 48, 48, 51, 125]
/-- `"{3,2}"` -/
def wBraceInv32 : OdinString := #[123, 51, 44, 50, 125]
/-- `"{5,1}"` -/
def wBraceInv51 : OdinString := #[123, 53, 44, 49, 125]
/-- `"{255}"` -/
def wBraceCap255 : OdinString := #[123, 50, 53, 53, 125]
/-- `"{256}"` -/
def wBraceOverflow256 : OdinString := #[123, 50, 53, 54, 125]
/-- `"{1,255}"` -/
def wBraceMaxOverflow : OdinString := #[123, 49, 44, 50, 53, 53, 125]
/-- `"{1,256}"` -/
def wBraceMaxOverflow256 : OdinString := #[123, 49, 44, 50, 53, 54, 125]
/-- `"{3"` -/
def wBraceUnclosed1 : OdinString := #[123, 51]
/-- `"{3,"` -/
def wBraceUnclosed2 : OdinString := #[123, 51, 44]
/-- `"{3,5"` -/
def wBraceUnclosed3 : OdinString := #[123, 51, 44, 53]
/-- `"{}"` -/
def wBraceEmpty : OdinString := #[123, 125]
/-- `"{,3}"` -/
def wBraceNoMin : OdinString := #[123, 44, 51, 125]
/-- `"{2}?"` -/
def wBraceLazyExact : OdinString := #[123, 50, 125, 63]
/-- `"{2,}?"` -/
def wBraceLazyOpen : OdinString := #[123, 50, 44, 125, 63]
/-- `"{1,3}?"` -/
def wBraceLazyRange : OdinString := #[123, 49, 44, 51, 125, 63]
/-- `"{0}"` -/
def wBraceZero : OdinString := #[123, 48, 125]
/-- `"{0,0}"` -/
def wBraceZeroZero : OdinString := #[123, 48, 44, 48, 125]

-- Bracket class witnesses
/-- `"[a-z]"` -/
def wClsAz : OdinString := #[91, 97, 45, 122, 93]
/-- `"[^0-9]"` -/
def wClsNegDigits : OdinString := #[91, 94, 48, 45, 57, 93]
/-- `"[\\d_]"` -/
def wClsShorthand : OdinString := #[91, 92, 100, 95, 93]
/-- `"[]a]"` -/
def wClsLeadingRbrack : OdinString := #[91, 93, 97, 93]
/-- `"[^]]"` -/
def wClsNegRbrack : OdinString := #[91, 94, 93, 93]
/-- `"[a-]"` -/
def wClsTrailingDash : OdinString := #[91, 97, 45, 93]
/-- `"[\\--0]"` -/
def wClsEscRange : OdinString := #[91, 92, 45, 45, 48, 93]
/-- `"[z-a]"` -/
def wClsInvZa : OdinString := #[91, 122, 45, 97, 93]
/-- `"[\\--+]"` -/
def wClsInvEsc : OdinString := #[91, 92, 45, 45, 43, 93]
/-- `"[abc"` -/
def wClsUnclosed : OdinString := #[91, 97, 98, 99]
/-- `"[^]"` -/
def wClsNegEmptyUnclosed : OdinString := #[91, 94, 93]
/-- `"[]"` -/
def wClsEmptyUnclosed : OdinString := #[91, 93]
/-- `"[a\\"` -/
def wClsTrailBackslash : OdinString := #[91, 97, 92]
/-- `"[\\n]"` -/
def wClsBadEscNewline : OdinString := #[91, 92, 110, 93]
/-- `"[a-\\d]"` -/
def wClsBadRangeShorthand : OdinString := #[91, 97, 45, 92, 100, 93]
/-- `"[a-z9-0]"` -/
def wClsBugDirtyInverted : OdinString := #[91, 97, 45, 122, 57, 45, 48, 93]
/-- `"[ab\\"` -/
def wClsBugDirtyTrailBs : OdinString := #[91, 97, 98, 92]
/-- `"[\\d-z]"` -/
def wClsBugShorthandDash : OdinString := #[91, 92, 100, 45, 122, 93]

-- Replacement template witnesses
/-- `"$1"` -/
def wReplDollar1 : OdinString := #[36, 49]
/-- `"\\1"` -/
def wReplBack1 : OdinString := #[92, 49]
/-- `"$9"` -/
def wReplDollar9 : OdinString := #[36, 57]
/-- `"\\\\1"` -/
def wReplEscBs1 : OdinString := #[92, 92, 49]
/-- `"ok\\"` -/
def wReplTrailBs : OdinString := #[111, 107, 92]
/-- `"ok$"` -/
def wReplTrailDollar : OdinString := #[111, 107, 36]
/-- `"$$"` -/
def wReplDoubleDollar : OdinString := #[36, 36]
/-- `"$$1"` -/
def wReplDoubleDollar1 : OdinString := #[36, 36, 49]
/-- `"\\$1"` -/
def wReplBsDollar1 : OdinString := #[92, 36, 49]
/-- `"hello"` -/
def wReplPlain : OdinString := #[104, 101, 108, 108, 111]
/-- `"[$1-\\0-\\\\]"` -/
def wReplMixed : OdinString := #[91, 36, 49, 45, 92, 48, 45, 92, 92, 93]
/-- `"abcdef"` -/
def wSampleSrc : OdinString := #[97, 98, 99, 100, 101, 102]
/-- `"X"` -/
def wGroupX : OdinString := #[88]
/-- `"all"` -/
def wGroupAll : OdinString := #[97, 108, 108]
/-- `"$X"` -/
def wOutDollarX : OdinString := #[36, 88]
/-- `"\\X"` -/
def wOutBsX : OdinString := #[92, 88]
/-- `"\\1"` literal output -/
def wOutBs1 : OdinString := #[92, 49]
/-- `"[cd-abcdef-\\]"` -/
def wOutMixed : OdinString := #[91, 99, 100, 45, 97, 98, 99, 100, 101, 102, 45, 92, 93]
/-- `"a"` -/
def wReplA : OdinString := #[97]

end TinyQueryVerified.Stage25RegexpSpec

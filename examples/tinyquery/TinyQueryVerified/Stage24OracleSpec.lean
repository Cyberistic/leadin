import LeadinTrusted.Semantics
import TinyQueryVerified.Stage24OracleCaptured

open LeadinTrusted
open TinyQueryVerified.Stage24OracleCaptured

namespace TinyQueryVerified.Stage24OracleSpec

def sNegRowCount : OdinString :=
  #[58, 32, 110, 101, 103, 97, 116, 105, 118, 101, 32,
    114, 111, 119, 32, 99, 111, 117, 110, 116, 32] -- ": negative row count "

def sUncheckedPrefix : OdinString :=
  #[117, 110, 99, 104, 101, 99, 107, 101, 100, 58, 32] -- "unchecked: "

def sExp0 : OdinString :=
  #[58, 32, 101, 120, 112, 101, 99, 116, 101, 100, 32, 48, 32,
    114, 111, 119, 115, 44, 32, 103, 111, 116, 32] -- ": expected 0 rows, got "

def sExpAtMost1 : OdinString :=
  #[58, 32, 101, 120, 112, 101, 99, 116, 101, 100, 32, 97, 116, 32,
    109, 111, 115, 116, 32, 49, 32, 114, 111, 119, 44, 32, 103, 111, 116, 32] -- ": expected at most 1 row, got "

def sExpExactly1 : OdinString :=
  #[58, 32, 101, 120, 112, 101, 99, 116, 101, 100, 32, 101, 120, 97,
    99, 116, 108, 121, 32, 49, 32, 114, 111, 119, 44, 32, 103, 111, 116, 32] -- ": expected exactly 1 row, got "

def sPassEq : OdinString := #[112, 97, 115, 115, 61] -- "pass="
def sSpaceFailEq : OdinString := #[32, 102, 97, 105, 108, 61] -- " fail="
def sSpaceUncheckedEq : OdinString :=
  #[32, 117, 110, 99, 104, 101, 99, 107, 101, 100, 61] -- " unchecked="

/-- Reference specification of `oracle.odin:verify_claim`. -/
def verifyClaimSpec (claim : uop_Claim) (row_count : I64) : Check :=
  if row_count < (0 : I64) then
    { status := .FAIL, message := claim.reason ++ sNegRowCount ++ odinFormatI64 row_count }
  else
    match claim.proof with
    | .UNKNOWN =>
      { status := .UNCHECKED, message := sUncheckedPrefix ++ claim.reason }
    | .NONE =>
      if row_count == (0 : I64) then
        { status := .PASS, message := claim.reason }
      else
        { status := .FAIL, message := claim.reason ++ sExp0 ++ odinFormatI64 row_count }
    | .AT_MOST_ONE =>
      if row_count <= (1 : I64) then
        { status := .PASS, message := claim.reason }
      else
        { status := .FAIL, message := claim.reason ++ sExpAtMost1 ++ odinFormatI64 row_count }
    | .EXACTLY_ONE =>
      if row_count == (1 : I64) then
        { status := .PASS, message := claim.reason }
      else
        { status := .FAIL, message := claim.reason ++ sExpExactly1 ++ odinFormatI64 row_count }

/-- Saturating signed 64-bit increment (clamps at `i64MaxInt` without wraparound). -/
def satInc (x : I64) : I64 :=
  if x < Int64.ofInt i64MaxInt then x + (1 : I64) else x

/-- Reference specification of `oracle.odin:record` on a non-nil `Coverage`. -/
def recordSpec (cov : Coverage) (c : Check) : Coverage :=
  match c.status with
  | .PASS => { cov with pass := satInc cov.pass }
  | .FAIL => { cov with fail := satInc cov.fail }
  | .UNCHECKED => { cov with unchecked := satInc cov.unchecked }

/-- Reference specification of `oracle.odin:summary`. -/
def summarySpec (cov : Coverage) : OdinString :=
  sPassEq ++ odinFormatI64 cov.pass ++
  sSpaceFailEq ++ odinFormatI64 cov.fail ++
  sSpaceUncheckedEq ++ odinFormatI64 cov.unchecked

/-- Concrete witnesses for bug proofs and golden formatting checks. -/
def wLimit1 : OdinString := #[76, 73, 77, 73, 84, 32, 49] -- "LIMIT 1"
def wLimit0 : OdinString := #[76, 73, 77, 73, 84, 32, 48] -- "LIMIT 0"
def wPkEq : OdinString := #[80, 75, 32, 61] -- "PK ="
def wI64Max : I64 := Int64.ofInt i64MaxInt
def wI64Min : I64 := Int64.ofInt i64MinInt

def wSummaryZero : OdinString :=
  #[112, 97, 115, 115, 61, 48, 32, 102, 97, 105, 108, 61, 48, 32,
    117, 110, 99, 104, 101, 99, 107, 101, 100, 61, 48] -- "pass=0 fail=0 unchecked=0"

def wSummaryExtremes : OdinString :=
  sPassEq ++ #[57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 55] ++
  sSpaceFailEq ++ #[45, 57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 56] ++
  sSpaceUncheckedEq ++ #[45, 49] -- "pass=9223372036854775807 fail=-9223372036854775808 unchecked=-1"

def wEmptyNoneFail2 : OdinString := sExp0 ++ #[50] -- ": expected 0 rows, got 2"

end TinyQueryVerified.Stage24OracleSpec

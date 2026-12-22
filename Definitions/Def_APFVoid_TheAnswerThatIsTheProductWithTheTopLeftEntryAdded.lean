/-
name: APFVoid_TheAnswerThatIsTheProductWithTheTopLeftEntryAdded
title: The answer that is the product with the top left entry added
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange the two members and then knock the first, Closet 8c27fc359, void/exchange-mates-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 oneNumber: the product reading with the top left entry added to its real part. rawPair: one held pair as an array. oppositeSign, fourLeft, fourRight: the four-term sums.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheFirstMemberKnockedOrNotWhetherTheTwoTopSignsAgreeAndTheReachedPair
import Theorems.Thm_APFVoid_exchange_and_then_one_first_knock_leave_the_headings_alike_and_on_one_reached_pair_the_reading_is_alike_just_when_the_two_turns_are

set_option autoImplicit false

namespace Astra.ExchangeMates316

open APFSib.JointSheets Seeker.Keep233

open Seeker.Meet317 (valNum)

open Astra.SumDetector316

/-- A single Gaussian integer records the same distinctions as the four heading
    tests and the extra diagonal sign on the actual single-pair preparations. -/
def oneNumber : JointM →+ GaussianInt where
  toFun A := ⟨(productReading A).re + A 0 0, (productReading A).im⟩
  map_zero' := by apply Zsqrtd.ext <;> simp [productReading]
  map_add' A B := by apply Zsqrtd.ext <;> simp [productReading] <;> ring

def rawPair (a b : Signs) := pairM (valNum a) (valNum b)

def oppositeSign : Signs := (false,false)

def fourLeft := 3 • rawPair rightSign rightSign + rawPair leftSign leftSign

def fourRight := 2 • rawPair leftSign oppositeSign + 2 • rawPair leftSign rightSign

end Astra.ExchangeMates316

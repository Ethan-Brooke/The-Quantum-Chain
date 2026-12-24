/-
name: APFAuditor_once_the_row_with_the_first_member_at_rest_is_read_every_pair_is_read_and_there_is_one_reading_of_sums_with_exactly_the_kernel_of_the_product
title: Once the row with the first member at rest is read, every pair is read, and there is one reading of sums with exactly the kernel of the product
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 236, 21 December 2026, Closet auditor/236; research, carried under record 196. Definitions are placed apart from theorems. One proof step is done by counting, in place of a raised limit. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. collapses, anchorExists, calibrated: a receiver that passes can be read on four settings, and that reading then gives the sum on all sixteen.
 2. allHeld: there is one additive reading of all sums of pairs that agrees with it; a knock of the first and a knock of the second do the same to it, and both together turn it over.
 3. anySigned: so for any faithful signed additive reading, whatever its units and way round.
 4. concrete, working: the answer may sit on the first ring alone, and the ordinary receiver passes.
note: The numbers come after the equalities. That sums are read additively is the step from the table to numbers. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AReadingSetOnTheRowWithTheFirstMemberAtRestAndTheReceiverThatAnswersOnTheFirstRing
import Theorems.Thm_APFAuditor_on_the_original_service_the_test_of_four_uses_is_met_by_paid_futures_exactly_when_the_receivers_table_meets_it
import Definitions.Def_APFAuditor_ASeriesOfPaidUsesOfAReceiverOnTheOriginalServiceAndTheTestInPaidFutures

set_option autoImplicit false

namespace Seeker.Audit236

open Seeker.Cancel321

open Seeker.Effects321 Seeker.Duty321

open Seeker.Trial320

open Seeker.Other319 (mirror lead)

open Seeker.Serial319 (fine doubleRoom doubleWord)

open Seeker.Pack320 Seeker.Meet317

open Seeker.Close318

open APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316

open Seeker.Reuse116 (remaining)

open Seeker.Families090 (cellTest90)

open Astra.RecordRefinement316 Astra.Apparatus316

open APFSib.JointSheets

open Seeker.Frame194 (swapCtx exchangeRoom)

variable {t : Room} {v : Offer}

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)

open APFOne.OccupiedFlight (charge charge_append)

open APFOccupant.AnyRings APFOccupant.RingWords

open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)

open Seeker.Pair083 (named83)

open Seeker.Return (cls satisfies)

open Seeker.Price086 (bill86)

variable {y : Room}

open Whole335 Cycle326 Contact326

open Sum328 Axes335

variable {F : Receiver}

theorem ident (a : Pattern) : phase (base,phase a) = phase a := by
  generalize phase a = z
  rcases z with ⟨i,j⟩
  cases i <;> cases j <;> rfl

theorem collapses (h : passes F) (a : Pattern) :
    F (base,phase a) = F a :=
  (classes h _ _).mpr ((Six335.exactly _ Six335.live _ _).mp (ident a))

theorem anchorExists (h : passes F) : ∃ r, anchored F r := by
  let f := fun z => F (base,z)
  have i : Function.Injective f := by
    intro a b e
    exact rightUnique base a b ((Six335.exactly _ Six335.live _ _).mpr ((classes h _ _).mp e))
  exact ⟨Function.invFun f,Function.leftInverse_invFun i⟩

theorem calibrated (h : passes F) {r : Pattern → Signs} (d : anchored F r)
    (a : Pattern) : r (F a) = phase a :=
  (congrArg r (collapses h a).symm).trans (d _)

theorem allHeld (h : passes F) {r : Pattern → Signs} (d : anchored F r) :
    (∃! R : JointM →+ GaussianInt, ∀ a, R (array a) = decode (r (F a))) ∧
    Loss318.exactOn Numbers328.numeric true ∧
    ∀ X, Numbers328.numeric (knockFirst X) = Numbers328.numeric (knockSecond X) ∧
      Numbers328.numeric (knockFirst (knockSecond X)) = -Numbers328.numeric X := by
  have n (a : Pattern) : Numbers328.numeric (array a) = decode (phase a) := (decodeZero a).symm
  refine ⟨⟨Numbers328.numeric,fun a => ?_,fun R e => Signed335.only R (fun a => ?_)⟩,
    Signed335.allSums _ Six335.live Numbers328.numeric n⟩
  · rw [calibrated h d]
    exact n a
  · rw [e,calibrated h d]
    rfl

/-- No choice of units or hand for an already faithful signed additive reading.
    The proof of the additive step follows Signed335.allSums. -/
theorem anySigned (k : passes F) (q : Pattern → Signs)
    (faith : ∀ a b, q a = q b ↔ F a = F b)
    (R : JointM →+ GaussianInt) (d : ∀ a, R (array a) = decode (q a)) :
    Loss318.exactOn R true ∧
    ∀ X, R (knockFirst X) = R (knockSecond X) ∧
      R (knockFirst (knockSecond X)) = -R X := by
  have exactly' (a b : Pattern) := (faith a b).trans (classes k a b)
  have agrees (a b : Pattern) (h : productReading (array a) = productReading (array b)) :
      R (array a) = R (array b) := by rw [d,d,(exactly' a b).mpr h]
  have e : point 0 = array (base,base) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have h : Sum328.twoTies R := by
    unfold Sum328.twoTies
    rw [e,show point hiddenStep = array (inputs false Cycle326.three) from literalPair false Cycle326.three,
      show point firstStep = array (inputs false base) from literalPair false base,
      show point secondStep = array (inputs true base) from literalPair true base]
    exact ⟨agrees _ _ (by decide),agrees _ _ (by decide)⟩
  refine ⟨noMore R h ?_,turns R fromTorsion h⟩
  rw [e,show point firstStep = array (inputs false base) from literalPair false base,d,d]
  apply nonparallel
  · exact fun t => (by decide : productReading (array (base,base)) ≠
      productReading (array (inputs false base))) ((exactly' _ _).mp (Keep233.injective t))
  · have neg : array (Cycle326.two,base) = -array (base,base) := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide
    have a := d (Cycle326.two,base)
    rw [neg,map_neg,d] at a
    rw [a]
    exact fun t => (by decide : productReading (array (Cycle326.two,base)) ≠
      productReading (array (inputs false base))) ((exactly' _ _).mp (Keep233.injective t))

theorem concrete : passes firstOnly := by
  refine ⟨fun a m => ?_,(base,base),by decide⟩
  change tail3 firstOnly (nextAt firstOnly m (phase a,base)) = (phase a,base)
  generalize phase a = z
  rcases m with ⟨i,j⟩
  rcases z with ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem working : passes (Answer336.output Extra336.clear) := by
  refine ⟨fun a m => ?_,(base,base),by decide⟩
  let F := Answer336.output Extra336.clear
  change tail3 F (nextAt F m (base,phase a)) = (base,phase a)
  generalize phase a = z
  rcases m with ⟨i,j⟩
  rcases z with ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> decide

end Seeker.Audit236

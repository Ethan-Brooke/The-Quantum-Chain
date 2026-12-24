/-
name: APFSeeker_The_guard_the_paid_futures_and_the_field_give_one_and_the_same_bit_and_with_it_the_ordered_reading_is_the_only_one_that_fits_at_every_precision
title: The guard, the paid futures and the field give one and the same bit, and with it the ordered reading is the only one that fits at every precision
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 371 (Closet seeker/371), 23 December 2026, 13:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. early, pricesAgree, incidence, agrees: one bit had in three ways.
 2. atEveryScale, uniqueReading: just one reading fits.
 3. toChain: for a rule that is linear in the matrix.
note: P11 stays counted. The formula of the chain enters at the last step, in the open. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheComparisonOf370FromAnySourceOfTheBit
import Theorems.Thm_APFSeeker_From_such_launches_come_the_coordinates_the_reference_and_the_comparison_of_370_and_at_every_precision_just_one_reading_fits_them
import Theorems.Thm_APFSeeker_Two_present_signs_have_the_paid_futures_of_two_empty_seats_exactly_when_they_are_opposed_so_any_label_that_is_right_about_the_empty_one_gives_the_same_bit
import Theorems.Thm_APFSeeker_Which_of_the_five_guards_of_035_can_run_tells_agreement_at_three_units_and_the_room_put_back_keeps_no_mark_of_it
import Definitions.Def_APFSeeker_TheComparisonOf370FromOriginalLaunches
import Definitions.Def_APFSeeker_AlikeWithTheEmptyControlInEveryPaidWord
import Definitions.Def_APFSeeker_AgreementToldByWhichGuardRuns

set_option autoImplicit false

noncomputable section

namespace Seeker.Link371

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370

open APFOne (gTwo cap)

open scoped Classical

variable {n : ℕ} (C : NNReal) (hc : 1 ≤ C) (hr : APFOne.Respects C)

include hc hr in
theorem early (x y : Bool) : guardBit C x y = intensity (seat x) (seat y) := by
  rw [guardBit,active_iff C hc hr,bit]
  have z : Astra.UnitSeats096.index (seat x) (seat y) = 2 ↔ x ≠ y := zero x y
  by_cases e : y=x
  · subst y; simp [z]
  · simp [e,z,Ne.symm e]

include hc hr in
theorem pricesAgree (ok : 6 ≤ cap C gTwo) (x y : Bool) :
    guardBit C x y = pulse C x y ∧
    pulse C x y = intensity (seat x) (seat y) ∧
    intensity (seat x) (seat y) = (bill C x y : ℝ) - 5 := by
  have h := (detected C (le_trans (by norm_num : (5:NNReal) ≤ 6) ok) x y).1
  refine ⟨(early C hc hr x y).trans h.symm,h,?_⟩
  rw [bit,price C hc hr ok]
  cases x <;> cases y <;> norm_num

variable (G : Bool → Bool → ℝ) (δ : NNReal)

variable (m : Made) (K : ℕ → NNReal) (hK : ∀ g, δ * (2 * g : ℕ) ≤ K g) (hd : 0 < δ)

variable (obs : ∀ x y, G x y = intensity (seat x) (seat y))

include obs hK

theorem incidence (p : Outs n) (w : List (RMove n)) (e : Outs n) :
    measure G δ p w e = paidMax m δ K p w e := by
  rw [measure,paid_eq m δ K hK,calibration_eq]
  simp only [obs,bit]
  rw [alike,← Finset.sum_filter]
  simp

theorem agrees (j : Rd n) (w : List (RMove n)) (p e : Batch n) :
    coordinates G δ j p = point m δ K j p ∧
    coordinates G δ j e = point m δ K j e ∧
    standard G δ j p e = referenceBill m δ K j p e ∧
    scoreOf G δ j w p e = compareAt m δ K j w p e := by
  simp only [coordinates,point,fromBills,standard,referenceBill,scoreOf,compareAt,readings,
    incidence G δ m K hK obs,eq_self,true_and]

theorem atEveryScale (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) (r : ℝ) :
    fitsAt G δ j w x y r ↔ approaches m δ K j w x y r := by
  simp only [fitsAt,tolerance,coordinates,point,fromBills,standard,referenceBill,
    scoreOf,compareAt,readings,incidence G δ m K hK obs]

include hd m

theorem uniqueReading (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) (r : ℝ) :
    fitsAt G δ j w x y r ↔ r = tally w x y :=
  (atEveryScale G δ m K hK obs j w x y r).trans (graph m δ K hK hd j w x y r)

theorem toChain (j : Rd n)
    (A : (Fin n → ℂ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ) :
    (∀ w x y, fitsAt G δ j w x y (A x y (ract w))) ↔
    ∀ x y, A x y = twoEnded x y := by
  simp only [atEveryScale G δ m K hK obs]
  exact assignment m δ K hK hd j A

end Seeker.Link371

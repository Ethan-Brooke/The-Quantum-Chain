/-
name: APFSeeker_One_original_launch_for_each_output_costs_five_units_and_one_more_for_each_match_and_what_is_over_the_five_is_the_greatest_draw_of_the_rebuilt_run
title: One original launch for each output costs five units and one more for each match, and what is over the five is the greatest draw of the rebuilt run
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 371 (Closet seeker/371), 23 December 2026, 13:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. answer, price: for one output.
 2. gross_eq, bridge: for a list of outputs, and the bill of the rebuilt run.
note: P11 stays counted. The five units stay in the bill. The rebuilt run is of the listed rings. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheBillOfOneLaunchForEachOutput
import Theorems.Thm_APFSeeker_On_two_present_signs_a_making_at_home_runs_at_six_units_exactly_when_they_agree_and_the_reread_of_one_port_at_five_units_exactly_when_they_are_opposed
import Definitions.Def_APFSeeker_TwoPresentSignsAndTheTwoQuestionsOfThem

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

open APFOne (gTwo InClass cap)

open APFOne.OccupiedFlight (charge)

open Astra.EmissionMultiplicity (source)

open scoped Classical

variable (C : NNReal) (hc : 1 ≤ C) (hr : APFOne.Respects C) (ok : 6 ≤ cap C gTwo)

include ok in
theorem answer (x y : Bool) :
    fired C x y = decide (x=y) ∧
    ∀ b, InClass C gTwo source ⟨_,test x y b⟩ ↔ b = fired C x y := by
  have e : fired C x y = decide (x=y) := by
    rw [fired,responses]
    cases x <;> cases y <;> simp [ok]
  refine ⟨e, fun b => ?_⟩
  rw [e,responses,and_iff_left]
  cases b
  · exact le_trans (by norm_num : (5:NNReal) ≤ 6) ok
  · exact ok

include hc hr ok in
theorem price (x y : Bool) :
    bill C x y = 5 + (if y=x then 1 else 0) := by
  obtain ⟨e,h⟩ := answer C ok x y
  have value := (successful C hc hr x y _ ((h _).mpr (rfl : fired C x y = _))).1
  rw [bill,value,e]
  cases x <;> cases y <;> rfl

variable {n : ℕ}

include hc hr ok in
theorem gross_eq (p : Outs n) (w : List (RMove n)) (e : Outs n) :
    gross C p w e = 10*n + alike e (doneTo (holdsOf w) p) := by
  rw [gross]
  simp only [price C hc hr ok, Finset.sum_add_distrib]
  have base : (∑ _i : Rd n, (5:ℕ)) = 10*n := by
    simp [Rd,Fintype.card_prod]; omega
  rw [base,alike,← Finset.sum_filter]
  simp

variable (m : Made) (δ : NNReal) (K : ℕ → NNReal)

variable (hK : ∀ g, δ * (2 * g : ℕ) ≤ K g)

include hc hr ok hK in
theorem bridge (p : Outs n) (w : List (RMove n)) (e : Outs n) :
    excess C δ p w e = paidMax m δ K p w e := by
  rw [excess,gross_eq C hc hr ok,paid_eq m δ K hK,calibration_eq]
  push_cast
  ring

end Seeker.Link371

/-
name: APFVoid_the_original_switch_put_into_the_run_makes_a_later_question_unavailable_though_the_average_over_its_answers_is_a_half
title: The original switch, put into the run, makes a later question unavailable, though the average over its answers is a half
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. capture_outside_live: the switch leaves the listed marks in a state the later questions do not accept.
 2. take_at_paid: at the paid cuts the original choosing wire always takes the one side.
 3. direct_switch_D: so after it a later question cannot be asked, and the average of the two answers is a half all the same.
 4. grouped_screen_sum: with the grouped weights of Sib's row 201 the sum over the leaves is a half of the whole.
note: A control: that an average comes out is not that a choice was made. "Chance" in the names is a share computed from the settings, and no chance is claimed. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_the_two_first_answers_of_the_two_stage_trial_are_two_cuts_of_one_run_equal_weights_are_exactly_what_hides_which_and_the_same_wire_brings_both_back
import Definitions.Def_APFVoid_TwoCutsOfOneRunWithAWeightForEach
import Theorems.Thm_APFSeeker_the_existing_wire_selects_one_of_the_two_full_held_readings
import Theorems.Thm_APFSeeker_the_native_capture_keeps_the_first_ring_twice_and_registers_the_initial_sign

set_option autoImplicit false

namespace Astra.PriorControl315

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Domain089 (context89)

open Seeker.Self232 Seeker.Keep233 Seeker.Sheet222

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315

open Seeker.Timing247 (takeWire catchWire useWire changed)

open Seeker.Reuse116 (remaining)

open APFSib.TheFarEndAtTheEnds APFSib.TheFarEndOnTallies APFSib.K2Readout

open Astra.BoundaryAdditivity315 Astra.PhasePreparation315

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

/-- The original intermediate switch encoding uses complementary listed marks. -/
theorem capture_outside_live (p : paid C hr x w s) :
    ¬ drawn (changed catchWire s) := by
  obtain ⟨_,_,a,b⟩ := Seeker.Timing247.catching s p.2.2.1.2.2
  intro kept
  have f := a.symm.trans (kept 0)
  have g := b.symm.trans (kept 1)
  simp [f] at g

/-- At every certified cut from 315 the existing selection wire always reads
    true. Both held contexts become the old second held context. -/
theorem take_at_paid (p : paid C hr x w s) :
    let y := changed takeWire s
    value (s.2.1 0) = true ∧ paid C hr x (w.append (useWire takeWire)) y ∧
    (∀ j, context89 y.2 j = context89 s.2 1) ∧ alignedAt 0 y := by
  intro y
  have flag := p.2.2.1.2.1 0
  obtain ⟨left,right⟩ := Seeker.Timing247.selected s
  have picked := left.trans (if_pos flag)
  have both (j : Fin 2) : context89 y.2 j = context89 s.2 1 := by
    fin_cases j
    · exact picked
    · exact right
  have kept : drawn y := by
    intro j
    fin_cases j <;> apply p.2.2.1.2.1
  have liveY : live C hr y := by
    refine ⟨taskWith C hr s y.2 p.2.2.1.1 kept,kept,?_⟩
    intro j
    rw [both j]
    exact p.2.2.1.2.2 1
  obtain ⟨runs,charge⟩ := Seeker.Timing247.wireRun takeWire s
  refine ⟨flag,appendPaid p _ runs liveY charge,both,?_⟩
  change signAt y 0 = signAt y 1
  unfold signAt
  rw [both 0,both 1]

/-- Inserting that original switch at either scheduled slot makes the
    original D word unavailable although the equal-weight A/B screen average is a half. -/
theorem direct_switch_D (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (n : ℕ) :
    let a := (w.append (turns n)).append (useWire takeWire)
    let y := changed takeWire (resetTo n s)
    paid C hr x a y ∧ ¬ remaining C x a ⟨gTwo,stageWord s 2⟩ ∧
    chance y (screen s) = 0 ∧ weighted s (1/2) s = 1/2 := by
  intro a y
  obtain ⟨_,q,_,h⟩ := take_at_paid (setting p n).1
  have e : chance y (screen s) = chance s (screen s) :=
    alignedRead hc q h (show alignedAt 0 s from l.trans r.symm) (flipValid (rayData (received s)).2.2.1)
  have zero := e.trans ((halved s _).symm.trans (compatible (received s)).2)
  refine ⟨q,?_,zero,(weight_test hc p l r (1/2)).1 s⟩
  rw [stageIff hc q,zero]
  exact lt_irrefl _

/-- Coefficient interface for Sib row 201. The two premises are its exact
    grouped masses, with total mass M. The displayed attachment assigns
    each ahead leaf the early slot's conditional reading and each behind
    leaf the late slot's reading. It does not assert a physical routing. -/
theorem grouped_screen_sum (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (m : Fin 8 → ℝ) (M : ℝ)
    (ahead : m 0 + m 1 + m 4 + m 5 = M / 2)
    (behind : m 2 + m 3 + m 6 + m 7 = M / 2) (d : Room) :
    let a := chance (resetTo 1 s) (screen d)
    let b := chance (resetTo 3 s) (screen d)
    m 0*a + m 1*a + m 2*b + m 3*b + m 4*a + m 5*a + m 6*b + m 7*b = M / 2 := by
  intro a b
  have h := (weight_test hc p l r (1/2)).1 d
  change (1/2)*a + (1-1/2)*b = 1/2 at h
  calc
    _ = (m 0+m 1+m 4+m 5)*a + (m 2+m 3+m 6+m 7)*b := by ring
    _ = _ := by rw [ahead,behind]; linear_combination M*h

end Astra.PriorControl315

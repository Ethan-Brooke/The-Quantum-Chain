/-
name: APFSib_The_holds_of_n_held_rings_are_exactly_the_steps_that_change_no_bill_of_two_readings_or_of_one_with_the_other_knocked_and_the_mirror_changes_only_the_second
title: The holds of n held rings are exactly the steps that change no bill of two readings or of one with the other knocked, and the mirror changes only the second
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, call 8 and record 193 tested (Closet sib/Research/Held_rings_tested_2026-12-23 and What_a_hold_is_2026-12-23), 23 December 2026, 17:55 and 18:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 the_holds_are_exactly_the_steps_that_change_neither_bill, the_mirror_changes_no_bill, the_mirror_turns_the_way_round, the_mirror_is_no_hold.
note: The second bill is not had from the definition of a hold. Call 8 and record 193 stay in the count, and no saving is claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheMirrorOnOneRing
import Theorems.Thm_APFSib_A_step_on_the_readings_that_changes_no_bill_of_two_readings_is_a_rearrangement_of_the_outputs_with_each_turned_over_or_not_and_has_a_way_back
import Definitions.Def_APFSib_WhatTwoReadingsHaveAlikeAStepThatChangesNoBillAndAStepThatKeepsTheWayRound

set_option autoImplicit false

namespace APFSib.HoldFromTheBill

open APFSib.MobiusOccupant.ContextHoldReach APFSib.RingsFromTheKnock APFSib.HeldRingWorld

variable {n : ℕ}

/-- **4. The holds of the tree are exactly the steps that change neither bill:** not of any two readings, and not of any reading
with another knocked. -/
theorem the_holds_are_exactly_the_steps_that_change_neither_bill (f : Outs n → Outs n) :
    (KeepsTheBill f ∧ KeepsTheWayRound cknock f) ↔ ∃ h : Hold n, f = h.act := by
  constructor
  · rintro ⟨h, hk⟩
    obtain ⟨π, s, hf⟩ := a_step_that_changes_no_bill_is_a_rearrangement f h
    rw [turn_is_rearr] at hf
    have hr : Respects (rearr π s) := fun o => by rw [← hf]; exact it_goes_with_the_knock cknock f h hk o
    obtain ⟨σ, b, c, hm⟩ := (respects_iff π s).1 hr
    exact ⟨⟨σ, b, c⟩, by rw [hf]; exact funext hm⟩
  · rintro ⟨⟨σ, b, c⟩, rfl⟩
    obtain ⟨π, s, hm⟩ := mono_is_rearr σ b c
    have hf : Hold.act ⟨σ, b, c⟩ = turn π s := funext fun o => (hm o).symm
    have h : KeepsTheBill (Hold.act ⟨σ, b, c⟩) := by rw [hf]; exact a_rearrangement_changes_no_bill π s
    exact ⟨h, and_back _ _ h (mono_respects σ b c)⟩

theorem the_mirror_changes_no_bill : KeepsTheBill mirror :=
  a_rearrangement_changes_no_bill (1 : Equiv.Perm (Fin 1 × Bool)) fun p => p.2

theorem the_mirror_turns_the_way_round (o o' : Outs 1) : alike (mirror o) (cknock (mirror o')) + alike o (cknock o') = 2 := by
  have h : ∀ a b a' b' : Bool, (∀ x : Outs 1, x (0, false) = a → x (0, true) = b → ∀ y : Outs 1, y (0, false) = a' → y (0, true) = b' →
      alike (mirror x) (cknock (mirror y)) + alike x (cknock y) = 2) := by
    intro a b a' b' x h1 h2 y h3 h4
    unfold alike
    rw [Finset.card_filter, Finset.card_filter]
    simp only [Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Fintype.sum_bool, mirror, cknock,
      h1, h2, h3, h4, Bool.not_true, Bool.not_false]
    revert a b a' b'; intro a b a' b' _ _ _ _
    cases a <;> cases b <;> cases a' <;> cases b' <;> decide
  exact h _ _ _ _ o rfl rfl o' rfl rfl

theorem the_mirror_is_no_hold : ¬ ∃ h : Hold 1, mirror = h.act := by
  intro h
  have h1 := ((the_holds_are_exactly_the_steps_that_change_neither_bill mirror).2 h).2 (cknock fun _ => false) fun _ => false
  have h2 := the_mirror_turns_the_way_round (cknock fun _ => false) fun _ => false
  have h3 : alike (cknock fun _ : Fin 1 × Bool => false) (cknock fun _ => false) = 2 := by decide
  rw [h1, h3] at h2
  omega

end APFSib.HoldFromTheBill

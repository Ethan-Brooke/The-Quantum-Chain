/-
name: APFBuilder_the_memory_of_two_modulators_at_rest_is_a_state_of_two_held_rings_with_no_mark_lost_and_every_hold_is_run_by_wires_of_the_original_context
title: The memory of two modulators at rest is a state of two held rings with no mark lost, and every hold is run by wires of the original context
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 21 December 2026 (MSG builder 610), on the author's "yes" of 22:27 (record 250) and
 Sib 656 to 658; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Take the original memory of the two modulators, with both rings at rest. It is a state of two held rings, and no drawn form is
    lost: two memories that give the same rings are the same.
 2. The original knock of either place is a hold there, drawn form for drawn form. So is the exchange of the two places, which is one
    wire.
 3. Every hold of the two rings is run by a list of the original wires, whatever memory at rest it starts from.
note: Said of memories at rest. The records of the old context, and its grid, are not carried over by this row. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_HeldRingsMadeOfMarksTheOriginalMemoryAsTwoOfThemAndWhatItIsForWiresToRunAHold
import Theorems.Thm_APFBuilder_a_held_ring_drawn_in_marks_has_marks_3_and_7_as_its_outputs_the_original_knock_keeps_it_held_and_turns_them_a_quarter_and_every_two_outputs_are_met
import Definitions.Def_APFBuilder_AHeldRingDrawnInMarksItsTwoOutputsAndItsKnock

set_option autoImplicit false

namespace APFBuilder.OccupantRebuilt

open LawsOfForm APFPaper1.Continuation APFB06 APFMark.Inside APFMark.Wired

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFSib.HeldRingWorld (Hold Rd which_ring_is_read_against_is_a_name holds_respect_the_common_knock)

/-- **14. Nothing of the marks is lost.** Two memories at rest give the same two rings only when they are the same, drawn
form for drawn form. -/
theorem the_marks_are_kept_as_they_are (z z' : APFMark.Inside.St twoModulators) (h0 h1 h0' h1')
    (e : ringsOf z h0 h1 = ringsOf z' h0' h1') : z = z' := by
  have a := congrArg Subtype.val (congrFun e 0)
  have b := congrArg Subtype.val (congrFun e 1)
  exact a_state_of_the_context_of_two_is_fixed_by_its_two_parts z z' a b

/-- **15. The original knock of either place is a hold here,** drawn form for drawn form. -/
theorem the_original_knocks_are_holds (z : APFMark.Inside.St twoModulators) (h0 h1) :
    (∃ k0 k1, ringsOf (knockFirst z) k0 k1 = ofMarks.act 1 (oneKnock 0) (ringsOf z h0 h1)) ∧
      ∃ k0 k1, ringsOf (knockSecond z) k0 k1 = ofMarks.act 1 (oneKnock 1) (ringsOf z h0 h1) := by
  have f := a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part z
  have s := a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part z
  refine ⟨⟨by rw [f.1]; exact (the_native_knock ⟨_, h0⟩).1, by rw [f.2]; exact h1, funext fun r => ?_⟩,
    ⟨by rw [s.2]; exact h0, by rw [s.1]; exact (the_native_knock ⟨_, h1⟩).1, funext fun r => ?_⟩⟩
  · fin_cases r
    · exact Subtype.ext f.1
    · exact Subtype.ext f.2
  · fin_cases r
    · exact Subtype.ext s.2
    · exact Subtype.ext s.1

/-- **16. And so is the exchange of the two places.** -/
theorem the_exchange_of_the_places_is_a_hold (z : APFMark.Inside.St twoModulators) (h0 h1) :
    ∃ k0 k1, ringsOf (runWire twoModulators.dims exchangeWire z) k0 k1 =
      ofMarks.act 1 exchangeHold (ringsOf z h0 h1) := by
  have f : firstOf (runWire twoModulators.dims exchangeWire z) = secondOf z := by
    refine Prod.ext (funext fun i => rfl) (funext fun j => ?_)
    fin_cases j <;> rfl
  have s : secondOf (runWire twoModulators.dims exchangeWire z) = firstOf z := by
    refine Prod.ext (funext fun i => rfl) (funext fun j => ?_)
    fin_cases j <;> rfl
  refine ⟨by rw [f]; exact h1, by rw [s]; exact h0, funext fun r => ?_⟩
  fin_cases r
  · exact Subtype.ext f
  · exact Subtype.ext s

theorem run_by_wires_one_after_the_other (f f' : ofMarks.X 1 → ofMarks.X 1) (h : IsRunByWires f) (h' : IsRunByWires f') :
    IsRunByWires fun x => f' (f x) := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨L', hL'⟩ := h'
  refine ⟨L ++ L', fun z x d => ?_⟩
  have a : runAll (L ++ L') z = runAll L' (runAll L z) := List.foldl_append
  rw [a]
  exact hL' _ _ (hL z x d)

theorem doing_nothing_is_run_by_wires : IsRunByWires fun x => x := ⟨[], fun _ _ d => d⟩

theorem one_knock_acts {n : ℕ} (k : Fin (n + 1)) (x : ofMarks.X n) (r : Fin (n + 1)) :
    ofMarks.act n (oneKnock k) x r = if r = k then knockR (x r) else x r := by
  show knockR^[knocksOf (decide (r = k)) (decide (r = k))] (x r) = _
  by_cases h : r = k <;> simp [h, knocksOf]

theorem kn_acts (k : Fin 2) (x : ofMarks.X 1) : ofMarks.act 1 (oneKnock k) x = kn k x :=
  funext fun r => one_knock_acts k x r

theorem one_knock_is_run_by_wires (k : Fin 2) : IsRunByWires (kn k) := by
  rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) k with rfl | rfl
  · refine ⟨[knockFirstWire], ?_⟩
    rintro z x ⟨h0, h1, rfl⟩
    have a : runAll [knockFirstWire] z = knockFirst z := (each_knock_is_one_wire_of_the_context_of_two z).1
    rw [a, ← kn_acts]
    exact (the_original_knocks_are_holds z h0 h1).1
  · refine ⟨[knockSecondWire], ?_⟩
    rintro z x ⟨h0, h1, rfl⟩
    have a : runAll [knockSecondWire] z = knockSecond z := (each_knock_is_one_wire_of_the_context_of_two z).2
    rw [a, ← kn_acts]
    exact (the_original_knocks_are_holds z h0 h1).2

theorem knocks_of_a_ring_are_run_by_wires (k : Fin 2) (n : ℕ) : IsRunByWires (kn k)^[n] := by
  induction n with
  | zero => exact doing_nothing_is_run_by_wires
  | succ n ih =>
      have := run_by_wires_one_after_the_other _ _ ih (one_knock_is_run_by_wires k)
      have e : (fun x => kn k ((kn k)^[n] x)) = (kn k)^[n + 1] := by
        funext x; exact (Function.iterate_succ_apply' _ _ _).symm
      rwa [e] at this

theorem knocks_of_a_ring_read (k : Fin 2) (n : ℕ) (x : ofMarks.X 1) (r : Fin 2) :
    (kn k)^[n] x r = if r = k then knockR^[n] (x r) else x r := by
  induction n with
  | zero => by_cases h : r = k <;> simp [h]
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      show (if r = k then knockR ((kn k)^[n] x r) else (kn k)^[n] x r) = _
      rw [ih]
      by_cases h : r = k <;> simp [h]

/-- **17. Every hold of the two rings is run by wires of the original context,** drawn form for drawn form. -/
theorem every_hold_is_run_by_the_original_wires (h : Hold 2) : IsRunByWires (ofMarks.act 1 h) := by
  have ex : IsRunByWires fun (x : ofMarks.X 1) r => x (h.σ r) := by
    rcases (by decide : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1) h.σ with e | e
    · rw [e]; exact doing_nothing_is_run_by_wires
    · rw [e]
      refine ⟨[exchangeWire], ?_⟩
      rintro z x ⟨h0, h1, rfl⟩
      exact the_exchange_of_the_places_is_a_hold z h0 h1
  have b := run_by_wires_one_after_the_other _ _ (run_by_wires_one_after_the_other _ _ ex
    (knocks_of_a_ring_are_run_by_wires 0 (knocksOf (h.b 0) (h.c 0))))
    (knocks_of_a_ring_are_run_by_wires 1 (knocksOf (h.b 1) (h.c 1)))
  refine (congrArg IsRunByWires (funext fun x => funext fun r => ?_)).mp b
  show (kn 1)^[_] ((kn 0)^[_] _) r = knockR^[knocksOf (h.b r) (h.c r)] (x (h.σ r))
  refine (knocks_of_a_ring_read 1 _ _ r).trans ?_
  rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) r with rfl | rfl
  · exact (if_neg (by decide)).trans ((knocks_of_a_ring_read 0 _ _ 0).trans (if_pos rfl))
  · exact (if_pos rfl).trans (congrArg (knockR^[_]) ((knocks_of_a_ring_read 0 _ _ 1).trans (if_neg (by decide))))

end APFBuilder.OccupantRebuilt

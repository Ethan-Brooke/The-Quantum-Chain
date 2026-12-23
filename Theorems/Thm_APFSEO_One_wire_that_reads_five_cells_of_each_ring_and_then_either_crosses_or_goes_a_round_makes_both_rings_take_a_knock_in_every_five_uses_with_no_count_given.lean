/-
name: APFSEO_One_wire_that_reads_five_cells_of_each_ring_and_then_either_crosses_or_goes_a_round_makes_both_rings_take_a_knock_in_every_five_uses_with_no_count_given
title: One wire that reads five cells of each ring and then either crosses or goes a round makes both rings take a knock in every five uses, with no count given
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Does a crossing have to wait for the previous one to finish?" (Closet apf-seo/mobius-completion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. detect_ok, choose_reads, one_tick: the wire and what it does.
 2. normal_tick, gate_cycle, complete_cycles: repeated without end.
note: A choice of wire. The same trial has wires that cross early. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AWireThatFindsOutWhetherARingIsSettledAndThenCrossesOrGoesARound
import Theorems.Thm_APFSEO_On_a_ring_crossed_only_when_settled_five_of_its_nine_bits_are_needed_and_enough_to_tell_that_it_is_settled_and_once_it_may_be_crossed_early_all_nine_are_needed
import Definitions.Def_APFSEO_TheNineBitsOfARingAndWhichOfThemTellThatItIsSettled

set_option autoImplicit false

namespace CompletionStudy

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open APFMark.Inside (runWire thenWire)

open APFMark.Wired (one_wire_after_another_is_a_wire)

open WireCheck (G Mem Wire2 see mux branch)

open ReentryStudy (gate lit)

theorem detect_ok (z : Mem) (i : Fin 2) : see z (detect i) = ready (bank z i) := by
  unfold detect
  dsimp only
  rw [mux,mux,mux,mux,mux]
  fin_cases i
  · change see z (if ready (bank z 0) then .cross .blank else .blank) = ready (bank z 0)
    cases ready (bank z 0) <;> rfl
  · change see z (if ready (bank z 1) then .cross .blank else .blank) = ready (bank z 1)
    cases ready (bank z 1) <;> rfl

theorem choose_reads (z : Mem) (i j : Fin 2) :
    bank (runWire G.dims (choose i) z) j =
      if i = j then move (ready (bank z i)) (bank z j) else bank z j := by
  let f := if ready (bank z i) then feedbackAt i else refreshAt i
  have val (k : Fin (G.dims.2+1)) :
      value ((runWire G.dims (choose i) z).2 k) = value ((runWire G.dims f z).2 k) := by
    change see z (branch (detect i) fun b => if b then (feedbackAt i).2 k else (refreshAt i).2 k) = _
    rw [mux,detect_ok]
    unfold f
    split <;> rfl
  have eq : bank (runWire G.dims (choose i) z) j = bank (runWire G.dims f z) j := by
    fin_cases j <;> apply Prod.ext
    · exact val 0
    · exact funext fun _ => val _
    · exact val 9
    · exact funext fun _ => val _
  rw [eq]
  unfold f
  cases ready (bank z i)
  · exact refresh_reads _ _ _
  · exact feedback_reads _ _ _

theorem one_tick (z : Mem) (i : Fin 2) (l : lit z = true) (p : normalPath (bank z i)) :
    bank (runWire G.dims (gate chooseBoth) z) i = tick (bank z i) := by
  rw [guarded_reads z _ l,chooseBoth,one_wire_after_another_is_a_wire,choose_reads,
      choose_reads,choose_reads]
  have e : move (ready (bank z i)) (bank z i) = tick (bank z i) := by
    unfold move tick
    simp only [five_correct _ p]
  fin_cases i <;> exact e

theorem normal_tick (z : St) (p : normalPath z) : normalPath (tick z) := by
  rcases p with h|⟨x,h,k,rfl⟩
  · rw [tick,if_pos h]
    exact Or.inr ⟨z,h,0,rfl⟩
  · rw [tick,if_neg (show ¬ held (pulse k.val x) from before_rest _ h _ k.isLt)]
    by_cases e : k.val + 1 < 4
    · exact Or.inr ⟨x,h,⟨_,e⟩,rfl⟩
    · have a : k.val + 1 = 4 := by omega
      change normalPath (pulse (k.val+1) x)
      rw [a]
      exact Or.inl (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter x h).1

theorem gate_cycle (z : St) (hz : held z) (n : ℕ) :
    normalPath (tick^[n] z) := by
  induction n with
  | zero => exact Or.inl hz
  | succ n ih => rw [Function.iterate_succ_apply']; exact normal_tick _ ih

theorem complete_cycles (z : St) (hz : held z) (n : ℕ) :
    tick^[5*n] z = knock^[n] z ∧ held (knock^[n] z) := by
  induction n with
  | zero => exact ⟨rfl,hz⟩
  | succ n ih =>
    rw [show 5*(n+1) = 5+5*n by omega,Function.iterate_add_apply,ih.1,
      (first_return _ ih.2).1,Function.iterate_succ_apply' knock]
    exact ⟨rfl,(a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ ih.2).1⟩

end CompletionStudy

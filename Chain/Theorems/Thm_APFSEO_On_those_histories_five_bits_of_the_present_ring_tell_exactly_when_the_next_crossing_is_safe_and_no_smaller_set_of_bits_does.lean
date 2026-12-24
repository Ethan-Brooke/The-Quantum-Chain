/-
name: APFSEO_On_those_histories_five_bits_of_the_present_ring_tell_exactly_when_the_next_crossing_is_safe_and_no_smaller_set_of_bits_does
title: On those histories five bits of the present ring tell exactly when the next crossing is safe, and no smaller set of bits does
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. normal_signal, signal_after_move, local_criterion, local_cross: the signal and the rule agree.
 2. seen, five_inputs: the input and gates 2, 3, 6 and 7.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheSignalMadeOfTheInputAndFourGates
import Theorems.Thm_APFSEO_If_a_gate_changes_between_crossings_and_each_crossing_opens_a_bounded_response_with_one_end_then_after_any_number_of_crossings_the_ring_settles_to_that_many_knocks
import Definitions.Def_APFSEO_HistoriesInWhichEachCrossingOpensABoundedResponseWithOneEnd

set_option autoImplicit false

namespace CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

theorem normal_signal (u : St) (a : held u) (k : ℕ) (hk : k < 4) :
    (enabled (pulse k u) = true ↔ k = 3 ∧ u.1 = true) ∧
    (k = 3 → enabled (again u k) = false) := by
  rcases four u a with rfl|rfl|rfl|rfl <;> interval_cases k <;> decide

theorem signal_after_move {x z : St} (f : Follow true x z) :
    (enabled x = true ↔ Settles (CompletionStudy.flip x)) ∧
    (Settles (CompletionStudy.flip x) → enabled (CompletionStudy.flip x) = false) := by
  cases f with
  | rest a =>
    refine ⟨iff_of_true ?_ (fresh _ a),fun _ => ?_⟩ <;>
      rcases four _ a with rfl|rfl|rfl|rfl <;> decide
  | @normal u k a hk =>
    obtain ⟨t,d⟩ := normal_signal u a k hk
    exact ⟨t.trans ((or_iff_right (show k ≠ 4 by omega)).symm.trans
      (classify u a k (by omega)).symm),fun ok => d (((classify u a k (by omega)).mp ok).resolve_left (by omega)).1⟩
  | pendingStep b i e t =>
    have g := pending_fork b i e (t rfl)
    have tab : ∀ b i, extra i → enabled (true,node b i) ≠ true := by unfold extra; decide
    exact ⟨iff_of_false (tab b i e) g,fun q => absurd q g⟩

/-- No count, look-ahead or stored permission bit is needed to implement
    the two conditions on histories starting at a settled ring. -/
theorem local_criterion {u x : St} {n : ℕ} {p : Bool} (h : History u n p x) :
    enabled x = true ↔ p = true ∧ Settles (CompletionStudy.flip x) := by
  cases p
  · cases h with
    | cross a ok => simp [(signal_after_move (forecast a)).2 ok]
  · exact (signal_after_move (forecast h)).1.trans (and_iff_right rfl).symm

theorem local_cross {u x : St} {n : ℕ} {p : Bool} (h : History u n p x)
    (e : enabled x = true) : History u (n+1) false (CompletionStudy.flip x) := by
  obtain ⟨rfl,t⟩ := (local_criterion h).mp e
  exact History.cross h t

theorem seen (u : St) (a : held u) (k : ℕ) (h : k ≤ 4) : observed (pulse k u) :=
  ⟨u,1,_,gate_run (History.start a) a k h⟩

theorem five_inputs (s : Finset (Fin 9)) : readsEnough s ↔ inputs ⊆ s := by
  constructor
  · intro h
    have take (x y : St) (i : Fin 9) (a : observed x) (b : observed y)
        (e : ∀ j : Fin 9, j ≠ i → bit x j = bit y j) (d : enabled x ≠ enabled y) : i ∈ s := by
      by_contra absent
      exact d (h x y a b (fun j hj => e j (fun eq => absent (eq ▸ hj))))
    have start (x : St) (a : held x) : observed x := ⟨_,_,_,History.start a⟩
    intro i hi
    fin_cases i <;> first | exact absurd hi (by decide) | skip
    · exact take _ _ 0 (start z0 (by decide)) (seen z0 (by decide) 0 (by decide)) (by decide) (by decide)
    · exact take _ _ 3 (seen z2 (by decide) 3 (by decide)) (seen z2 (by decide) 2 (by decide)) (by decide) (by decide)
    · exact take _ _ 4 (seen z0 (by decide) 3 (by decide)) (seen z0 (by decide) 2 (by decide)) (by decide) (by decide)
    · exact take _ _ 7 (start z0 (by decide)) (seen z3 (by decide) 3 (by decide)) (by decide) (by decide)
    · exact take _ _ 8 (start z2 (by decide)) (seen z1 (by decide) 3 (by decide)) (by decide) (by decide)
  · intro sub x y _ _ e
    have g (i : Fin 9) (m : i ∈ inputs) := e i (sub m)
    change matchPairs (bit x 0) (bit x 3) (bit x 4) (bit x 7) (bit x 8) =
      matchPairs (bit y 0) (bit y 3) (bit y 4) (bit y 7) (bit y 8)
    rw [g 0 (by decide),g 3 (by decide),g 4 (by decide),g 7 (by decide),g 8 (by decide)]

end CausalOrder

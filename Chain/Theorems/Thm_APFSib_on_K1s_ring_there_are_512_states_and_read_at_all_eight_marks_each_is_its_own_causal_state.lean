/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_on_K1s_ring_there_are_512_states_and_read_at_all_eight_marks_each_is_its_own_causal_state
title: On K1's ring there are 512 states, and read at all eight marks each is its own causal state
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 08:06 ("keep going until it's done"). The same machine as the file on the
 reached states, on every state, reached or not; split into three files to keep each build under the 4 GB limit
 (record 176).
status: theorems on supplied definitions and checked data. Research under record 196; no count change.
statement: in words.
 1. (every_code_is_less_than_512), (turning_the_side_adds_256_to_the_code) and
    (every_number_below_512_is_the_code_of_the_state_it_codes).
 2. (there_are_512_states)
 3. (read_at_all_eight_marks_two_states_have_one_future_exactly_when_they_are_one) Two states with the same
    marks and opposite sides are parted by a listed word, one for each eight marks.
 4. (read_at_all_eight_marks_each_of_the_512_states_is_its_own_causal_state)
 With lemmas for checking a table in eight runs, used by the two companion files.
note: Context for the reached count: the trial's world is the 118 reached states.

 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_on_K1s_ring_118_states_are_reached_from_the_rests_and_read_at_marks_3_and_7_they_have_47_causal_states_at_mark_3_43_and_at_all_eight_marks_118

set_option autoImplicit false

namespace APFSib.E4Ring

open LawsOfForm APFSib.Predictor

theorem a_check_in_eight_runs_is_a_check_of_all (g : ℕ → Bool) (s : ℕ)
    (h0 : (List.range' 0 s).all g = true) (h1 : (List.range' s s).all g = true)
    (h2 : (List.range' (2 * s) s).all g = true) (h3 : (List.range' (3 * s) s).all g = true)
    (h4 : (List.range' (4 * s) s).all g = true) (h5 : (List.range' (5 * s) s).all g = true)
    (h6 : (List.range' (6 * s) s).all g = true) (h7 : (List.range' (7 * s) s).all g = true) :
    (List.range (8 * s)).all g = true := by
  rw [List.all_eq_true]
  intro k hk
  rw [List.mem_range] at hk
  have m : ∀ a, a * s ≤ k → k < a * s + s → (List.range' (a * s) s).all g = true → g k = true :=
    fun a h h' hc => List.all_eq_true.1 hc k (List.mem_range'_1.2 ⟨h, h'⟩)
  by_cases c1 : k < s
  · exact m 0 (by omega) (by omega) (by simpa using h0)
  by_cases c2 : k < 2 * s
  · exact m 1 (by omega) (by omega) (by simpa using h1)
  by_cases c3 : k < 3 * s
  · exact m 2 (by omega) (by omega) h2
  by_cases c4 : k < 4 * s
  · exact m 3 (by omega) (by omega) h3
  by_cases c5 : k < 5 * s
  · exact m 4 (by omega) (by omega) h4
  by_cases c6 : k < 6 * s
  · exact m 5 (by omega) (by omega) h5
  by_cases c7 : k < 7 * s
  · exact m 6 (by omega) (by omega) h6
  · exact m 7 (by omega) (by omega) h7

theorem a_check_of_the_rows_is_a_check_of_the_pairs (n N : ℕ) (hN : n ≤ N) (f : ℕ × ℕ → Bool)
    (h : (List.range N).all (fun i => (pairsOf n i).all f) = true) : (allPairs n).all f = true := by
  rw [allPairs, List.all_flatMap, List.all_eq_true]
  intro i hi
  exact List.all_eq_true.1 h i (List.mem_range.2 (lt_of_lt_of_le (List.mem_range.1 hi) hN))

theorem every_code_is_less_than_512 (z : St) : code z < 512 := by
  obtain ⟨a, s⟩ := z
  have e : s = ![s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7] := by funext i; fin_cases i <;> rfl
  rw [e]
  generalize s 0 = b0; generalize s 1 = b1; generalize s 2 = b2; generalize s 3 = b3
  generalize s 4 = b4; generalize s 5 = b5; generalize s 6 = b6; generalize s 7 = b7
  revert a b0 b1 b2 b3 b4 b5 b6 b7
  decide +kernel

theorem turning_the_side_adds_256_to_the_code (s : Fin 8 → Bool) : code (true, s) = code (false, s) + 256 ∧ code (false, s) < 256 := by
  have e : s = ![s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7] := by funext i; fin_cases i <;> rfl
  rw [e]
  generalize s 0 = b0; generalize s 1 = b1; generalize s 2 = b2; generalize s 3 = b3
  generalize s 4 = b4; generalize s 5 = b5; generalize s 6 = b6; generalize s 7 = b7
  revert b0 b1 b2 b3 b4 b5 b6 b7
  decide +kernel

theorem every_number_below_512_is_the_code_of_the_state_it_codes : (List.range 512).all (fun k => code (ofCode k) == k) = true := by decide +kernel

theorem what_holds_at_every_number_below_512_holds_at_every_state (P : St → Prop) [DecidablePred P] (hcheck : (List.range 512).all (fun k => decide (P (ofCode k))) = true)
    (z : St) : P z := by
  have := List.all_eq_true.1 hcheck _ (List.mem_range.2 (every_code_is_less_than_512 z))
  rw [the_code_of_a_state_gives_the_state_back] at this
  exact of_decide_eq_true this

theorem a_class_with_a_listed_code_is_met_by_some_state (n : ℕ) (cls reps : List ℕ)
    (h : (List.range n).all (fun i => decide (reps.getD i 0 < 512) && look cls (reps.getD i 0) == i) = true)
    (i : ℕ) (hi : i < n) : ∃ z : St, look cls (code z) = i := by
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  have hc := List.all_eq_true.1 every_number_below_512_is_the_code_of_the_state_it_codes _ (List.mem_range.2 this.1)
  simp only [beq_iff_eq] at hc
  exact ⟨ofCode (reps.getD i 0), by rw [hc, this.2]⟩

theorem there_are_512_states : Nat.card St = 512 := by
  let e : St ≃ Fin 512 :=
    { toFun := fun z => ⟨code z, every_code_is_less_than_512 z⟩
      invFun := fun k => ofCode k.1
      left_inv := the_code_of_a_state_gives_the_state_back
      right_inv := fun k => Fin.ext (by
        have := List.all_eq_true.1 every_number_below_512_is_the_code_of_the_state_it_codes k.1 (List.mem_range.2 k.2)
        simpa using this) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem for_each_eight_marks_a_listed_word_parts_the_two_sides : (List.range 256).all (fun g => decide (gatesCode (run move (sepSide.getD g []) (ofCode g)).2 ≠
    gatesCode (run move (sepSide.getD g []) (ofCode (g + 256))).2)) = true := by decide +kernel

theorem read_at_all_eight_marks_two_states_have_one_future_exactly_when_they_are_one (x y : St) : SameFuture move rawMarksAll x y ↔ x = y := by
  constructor
  · intro h
    obtain ⟨a, s⟩ := x
    obtain ⟨b, t⟩ := y
    have hst : s = t := h []
    subst hst
    have key : ∃ w, (run move w (false, s)).2 ≠ (run move w (true, s)).2 := by
      have hg := (turning_the_side_adds_256_to_the_code s).2
      have := List.all_eq_true.1 for_each_eight_marks_a_listed_word_parts_the_two_sides (gatesCode s) (List.mem_range.2 hg)
      have e1 : ofCode (gatesCode s) = (false, s) := the_code_of_a_state_gives_the_state_back (false, s)
      have e2 : ofCode (gatesCode s + 256) = (true, s) := by
        rw [gatesCode, ← (turning_the_side_adds_256_to_the_code s).1]; exact the_code_of_a_state_gives_the_state_back _
      rw [e1, e2] at this
      exact ⟨_, fun heq => (of_decide_eq_true this) (congrArg gatesCode heq)⟩
    obtain ⟨w, hw⟩ := key
    cases a <;> cases b
    · rfl
    · exact absurd (h w) hw
    · exact absurd (h w).symm hw
    · rfl
  · rintro rfl w
    rfl

theorem read_at_all_eight_marks_each_of_the_512_states_is_its_own_causal_state : Nat.card (CausalState move rawMarksAll) = 512 := by
  let f : CausalState move rawMarksAll → St :=
    Quotient.lift (fun x => x) (fun x y h => (read_at_all_eight_marks_two_states_have_one_future_exactly_when_they_are_one x y).1 h)
  have hf : Function.Bijective f := by
    constructor
    · intro p q hpq
      induction p using Quotient.inductionOn with
      | h x =>
        induction q using Quotient.inductionOn with
        | h y => exact Quotient.sound ((read_at_all_eight_marks_two_states_have_one_future_exactly_when_they_are_one x y).2 hpq)
    · intro z
      exact ⟨Quotient.mk _ z, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), there_are_512_states]

end APFSib.E4Ring

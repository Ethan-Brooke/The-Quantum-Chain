/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_the_half_turn_is_one_renaming_of_the_drawing_taking_the_first_held_state_to_the_third_the_two_moments_at_one_input_alike
title: The half turn is one renaming of the drawing that takes the first held state to the third: the two moments at
 one input alike
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 18:00 Pacific, "I AM NOT SATISFIED", after the proposed diff of 17:56 that would
 add S to the occupant's definition. Used: this packet's definitions and theorem files.
status: PROVED (standard axioms or fewer). No definitions.
statement: in words. A ring that halves (A) has held states h 0 to h 3; h 0 and h 2 are held at one input, h 1 and
 h 3 at the other.
 1. relabel_self: a renaming that keeps the drawing leaves the network as it is.
 2. fixed_points_reached_agree: two held states reached by one run at one input are one.
 3. two_on_step: under A, if the renaming takes held state c to held state c + 2, it takes c + 1 to c + 3.
 4. halfTurn_of_first_to_third, halfTurn_iff_first_to_third: under A, S holds exactly when one renaming of the marks
    keeps the drawing and takes the first held state to the third. The rest of S follows from the knocks.
 5. no_network_of_seven_marks_or_fewer_with_the_first_and_third_alike: so no network of seven marks or fewer meets
    A, B, Q, C and that.
 6. e4_is_the_only_eight_with_the_first_and_third_alike: and with crosses over at most two things, eight such marks
    are E4 renamed.
 7. sevenNet_tells_the_first_held_state_from_the_third: on sevenNet, at any held states meeting A, B, Q and C, no renaming keeping the drawing
    takes the first held state to the third.
note: What it shows. S is not a condition on all four knocks: it is one condition on two moments, the two at which
 the input stands the same way. Read in words (this seat's reading, not typed): the ring keeps no clock; the drawing
 does not tell those two moments apart. sevenNet tells them apart, so it can run on seven marks. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that
 K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_E4_is_the_only_network_of_eight_crosses_over_at_most_two_things_that_halves_is_read_by_two_in_quarter_turns_turns_one_mark_at_a_time_and_has_the_half_turn
import Theorems.Thm_APFSib_the_calculus_does_not_give_the_twins_a_seven_mark_network_of_crosses_over_two_things_meets_A_B_Q_C_and_has_no_twins_no_half_turn_no_counts

set_option autoImplicit false

namespace APFSib.EightMarks

/-- 1. A renaming that keeps the drawing leaves the network as it is. -/
theorem relabel_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Net n)
    (hw : ∀ i, w (σ i) = (w i).map (Equiv.optionCongr σ).toEmbedding) : relabelNet σ w = w := by
  funext j
  have e := hw (σ.symm j)
  rw [Equiv.apply_symm_apply] at e
  rw [relabelNet, ← e]

/-- 2. Two held states reached by one run at one input are one. -/
theorem fixed_points_reached_agree {n : ℕ} (w : Net n) (a : Bool) (z y y' : Fin n → Bool) (T T' : ℕ)
    (hT : run w a z T = y) (hy : step w a y = y) (hT' : run w a z T' = y') (hy' : step w a y' = y') :
    y = y' := by
  have e1 : run w a z (T + T') = y := by rw [← run_add, hT, run_fixed w a y hy]
  have e2 : run w a z (T' + T) = y' := by rw [← run_add, hT', run_fixed w a y' hy']
  rw [← e1, ← e2, Nat.add_comm]

/-- 3. Under A, a renaming keeping the drawing that takes held state `c` to `c + 2` takes `c + 1` to `c + 3`. -/
theorem two_on_step {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) (hA : Halves w h)
    (σ : Equiv.Perm (Fin n)) (hrel : relabelNet σ w = w) (c : Fin 4) (hc : h (c + 2) = h c ∘ σ.symm) :
    h (c + 1 + 2) = h (c + 1) ∘ σ.symm := by
  obtain ⟨hheld, hreach, _⟩ := hA
  obtain ⟨T, hT⟩ := hreach c
  obtain ⟨T', hT'⟩ := hreach (c + 2)
  have hin : inputAt (c + 2 + 1) = inputAt (c + 1) := by fin_cases c <;> rfl
  have hin2 : inputAt (c + 1 + 2) = inputAt (c + 1) := by fin_cases c <;> rfl
  have e3 : c + 2 + 1 = c + 1 + 2 := by fin_cases c <;> rfl
  have r1 : run w (inputAt (c + 1)) (h (c + 2)) T = h (c + 1) ∘ σ.symm := by
    have e := run_relabel σ w (inputAt (c + 1)) (h c) T
    rw [hrel, hT] at e
    rw [hc]
    exact e
  have f1 : step w (inputAt (c + 1)) (h (c + 1) ∘ σ.symm) = h (c + 1) ∘ σ.symm := by
    have e := step_relabel σ w (inputAt (c + 1)) (h (c + 1))
    rw [hrel, hheld (c + 1)] at e
    exact e
  rw [hin, e3] at hT'
  have f2 : step w (inputAt (c + 1)) (h (c + 1 + 2)) = h (c + 1 + 2) := by
    have e := hheld (c + 1 + 2)
    rw [hin2] at e
    exact e
  exact fixed_points_reached_agree w _ _ _ _ T' T hT' f2 r1 f1

/-- 4. Under A, one renaming keeping the drawing that takes the first held state to the third gives S. -/
theorem halfTurn_of_first_to_third {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) (hA : Halves w h)
    (σ : Equiv.Perm (Fin n)) (hw : ∀ i, w (σ i) = (w i).map (Equiv.optionCongr σ).toEmbedding)
    (h02 : ∀ i, h 2 (σ i) = h 0 i) : HalfTurn w h := by
  have hrel := relabel_self σ w hw
  have H0 : h (0 + 2) = h 0 ∘ σ.symm := by
    funext j
    have e := h02 (σ.symm j)
    rw [Equiv.apply_symm_apply] at e
    exact e
  have H1 := two_on_step w h hA σ hrel 0 H0
  have H2 := two_on_step w h hA σ hrel (0 + 1) H1
  have H3 := two_on_step w h hA σ hrel (0 + 1 + 1) H2
  have H : ∀ c : Fin 4, h (c + 2) = h c ∘ σ.symm := by
    intro c
    fin_cases c
    · exact H0
    · exact H1
    · exact H2
    · exact H3
  refine ⟨σ, hw, fun c i => ?_⟩
  have e := congrFun (H c) (σ i)
  simpa using e

/-- 4. Under A, S holds exactly when one renaming keeping the drawing takes the first held state to the third. -/
theorem halfTurn_iff_first_to_third {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) (hA : Halves w h) :
    HalfTurn w h ↔ ∃ σ : Equiv.Perm (Fin n),
      (∀ i, w (σ i) = (w i).map (Equiv.optionCongr σ).toEmbedding) ∧ ∀ i, h 2 (σ i) = h 0 i := by
  constructor
  · rintro ⟨σ, hw, hσ⟩
    exact ⟨σ, hw, fun i => hσ 0 i⟩
  · rintro ⟨σ, hw, h02⟩
    exact halfTurn_of_first_to_third w h hA σ hw h02

/-- 5. No network of seven marks or fewer meets A, B, Q, C and the first and third held states alike. -/
theorem no_network_of_seven_marks_or_fewer_with_the_first_and_third_alike {n : ℕ} (hn : n ≤ 7) (w : Net n)
    (h : Fin 4 → Fin n → Bool) (p q : Fin n) (hA : Halves w h) (hB : ReadByTwo h p q)
    (hQ : QuarterTurns h p q) (hC : OneAtATime w h)
    (hσ : ∃ σ : Equiv.Perm (Fin n),
      (∀ i, w (σ i) = (w i).map (Equiv.optionCongr σ).toEmbedding) ∧ ∀ i, h 2 (σ i) = h 0 i) : False :=
  no_network_of_seven_marks_or_fewer_meets_all hn w
    ⟨h, p, q, hA, hB, hQ, hC, (halfTurn_iff_first_to_third w h hA).2 hσ⟩

/-- 6. With crosses over at most two things, eight marks meeting A, B, Q, C and that are E4 renamed. -/
theorem e4_is_the_only_eight_with_the_first_and_third_alike (w : Net 8) (hcard : ∀ i, (w i).card ≤ 2)
    (h : Fin 4 → Fin 8 → Bool) (p q : Fin 8) (hA : Halves w h) (hB : ReadByTwo h p q)
    (hQ : QuarterTurns h p q) (hC : OneAtATime w h)
    (hσ : ∃ σ : Equiv.Perm (Fin 8),
      (∀ i, w (σ i) = (w i).map (Equiv.optionCongr σ).toEmbedding) ∧ ∀ i, h 2 (σ i) = h 0 i) :
    ∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = e4Net :=
  e4_is_the_only_eight w hcard ⟨h, p, q, hA, hB, hQ, hC, (halfTurn_iff_first_to_third w h hA).2 hσ⟩

/-- 7. sevenNet tells the first held state from the third: no renaming keeping its drawing takes one to the other. -/
theorem sevenNet_tells_the_first_held_state_from_the_third (h : Fin 4 → Fin 7 → Bool) (p q : Fin 7) (hA : Halves sevenNet h)
    (hB : ReadByTwo h p q) (hQ : QuarterTurns h p q) (hC : OneAtATime sevenNet h) :
    ¬ ∃ σ : Equiv.Perm (Fin 7),
      (∀ i, sevenNet (σ i) = (sevenNet i).map (Equiv.optionCongr σ).toEmbedding) ∧ ∀ i, h 2 (σ i) = h 0 i :=
  fun hσ => (sevenNet_has_no_twins_at_any_held_states h p q hA hB hQ hC).2.1
    ((halfTurn_iff_first_to_third sevenNet h hA).2 hσ)

end APFSib.EightMarks

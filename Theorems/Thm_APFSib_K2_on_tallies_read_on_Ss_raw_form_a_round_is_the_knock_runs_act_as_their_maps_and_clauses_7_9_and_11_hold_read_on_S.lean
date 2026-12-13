/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K2_on_tallies_read_on_Ss_raw_form_a_round_is_the_knock_runs_act_as_their_maps_and_clauses_7_9_and_11_hold_read_on_S
title: K2 on tallies, read on S's raw form: a round is the knock, runs act as their maps, and clauses 7, 9 and 11
 hold read on S
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 10:14 ("finish your todo list"), item M3: put the tallies restatement on S
 (MSG builder 330, item 1: K2's ends restated on S's raw form). Used: this packet's first theorem file, and pass
 605's definitions carried in this packet.
status: PROVED (standard axioms). No definitions. Revised 2026-12-12 11:43 (MSG builder 338): the end no longer has
 the both-ways conjunct; the old bytes are in Old/.
statement: in words. S's raw form is a pair of sides on each ring.
 1. One round of S, read as one number, is the knock: multiplication by i. The round back is multiplication by
    minus i, and both ways held together read as nought.
 2. The reading of a ring's two sides as one number adds as they add, and is one to one and onto; so is gaussN.
 3. A move on S, read as tallies, is its map of Gaussian integers; so is a run.
 4. Every statement of every tallies' number holds just when it holds read on S's raw form.
 5. Read on S: clause 7 (two runs told apart exactly when they differ by more than a Gaussian unit, n ≥ 1);
    clause 9 (the certain effect is the unit); clause 11 (states determine the order).
 6. the_K2_ends_read_on_S collects 1 (the round as the knock), 3, 2's gaussN and 5. Both ways held together (in 1)
    stays a theorem of its own and is not in the end: MSG builder 338 found it alone brings in record 122 part 2.
note: What it shows. The restated ends (the first theorem file) are K2's ends read on S's raw form: S's moves act on
 its pairs exactly as the runs' Gaussian-integer maps act on tallies, and the reading of the pairs as numbers is one
 to one and onto. It does not show that record 165 leaves (the count walk's and the author's question), or that S is
 ruled; pass 605's definitions are the builder's, unlanded.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K2OnTalliesSsRawFormReadAsTalliesARingsTwoSidesAsOneGaussianNumberMovesAndRunsOnSTheSameRatioAndAControlReadingOfFivesInTheFirstSize
import Theorems.Thm_APFSib_K2_on_tallies_over_the_gaussian_integers_K2s_ends_restated_without_the_masters_two_ended_score_state_or_scores_runs_told_apart_the_order_and_the_soundness_read_on_tallies

set_option autoImplicit false

namespace APFSib.K2OnTallies

open APFOccupant.RingWordsSpread APFOccupant.StripForm APFSib.K2Readout Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- One round of S, read as one Gaussian number, is the knock: multiplication by i. -/
theorem a_round_read_as_one_number_is_the_knock (x : ℤ × ℤ) : gaussOf (APFOccupant.StripForm.round x) = ⟨0, 1⟩ * gaussOf x := by
  rcases x with ⟨a, b⟩
  apply Zsqrtd.ext <;> simp [gaussOf, APFOccupant.StripForm.round, crossOne, reenter]

/-- The round the other way, read as one number, is multiplication by minus i. -/
theorem the_round_back_read_as_one_number (x : ℤ × ℤ) : gaussOf (roundBack x) = ⟨0, -1⟩ * gaussOf x := by
  rcases x with ⟨a, b⟩
  apply Zsqrtd.ext <;> simp [gaussOf, roundBack, crossOne, reenter]

/-- Both ways held together, read as one number, is nought. -/
theorem both_ways_read_as_one_number_is_nought (x : ℤ × ℤ) : gaussOf (bothWays x) = 0 := by
  rcases x with ⟨a, b⟩
  apply Zsqrtd.ext <;> simp [gaussOf, bothWays, APFOccupant.StripForm.round, roundBack, crossOne, reenter]

/-- Reading a ring's two sides as one number adds as the sides add, and is one to one and onto. -/
theorem gaussOf_add (x y : ℤ × ℤ) : gaussOf (x + y) = gaussOf x + gaussOf y := by
  apply Zsqrtd.ext <;> simp [gaussOf]

theorem gaussOf_bijective : Function.Bijective gaussOf := by
  refine ⟨fun x y h => ?_, fun z => ⟨(z.re, z.im), by apply Zsqrtd.ext <;> simp [gaussOf]⟩⟩
  have h1 := congrArg Zsqrtd.re h
  have h2 := congrArg Zsqrtd.im h
  simp [gaussOf] at h1 h2
  exact Prod.ext h1 h2

theorem gaussN_bijective : Function.Bijective (gaussN (n := n)) := by
  refine ⟨fun x y h => funext fun k => gaussOf_bijective.1 (congrFun h k), fun z => ?_⟩
  refine ⟨fun k => (gaussOf_bijective.2 (z k)).choose, funext fun k => ?_⟩
  exact (gaussOf_bijective.2 (z k)).choose_spec

/-- A move on S's raw form, read as tallies' numbers, is the move's map of Gaussian integers. -/
theorem gaussN_sMove (m : RMove n) (x : Fin n → ℤ × ℤ) : gaussN (sMove m x) = rmatZ m *ᵥ gaussN x := by
  funext a
  cases m with
  | knock k =>
    simp only [sMove, gaussN, rmatZ, mulVec_diagonal]
    by_cases h : a = k
    · subst h; simp [a_round_read_as_one_number_is_the_knock]
    · simp [Function.update_of_ne h]
  | exch σ =>
    simp only [sMove, gaussN, rmatZ, mulVec, dotProduct, of_apply]
    simp

/-- A run on S's raw form, read as tallies' numbers, is the run's map. -/
theorem gaussN_sRun (w : List (RMove n)) (x : Fin n → ℤ × ℤ) : gaussN (sRun w x) = ractZ w *ᵥ gaussN x := by
  induction w with
  | nil => simp [sRun, ractZ]
  | cons m w ih => rw [sRun, gaussN_sMove, ih, ractZ, mulVec_mulVec]

/-- Every statement of every tallies' number holds just when it holds read on S's raw form. -/
theorem read_on_S_is_read_on_tallies (P : (Fin n → GaussianInt) → Prop) :
    (∀ x : Fin n → ℤ × ℤ, P (gaussN x)) ↔ ∀ y, P y := by
  refine ⟨fun h y => ?_, fun h x => h _⟩
  obtain ⟨x, rfl⟩ := gaussN_bijective.2 y
  exact h x

/-- **Clause 7 read on S's raw form.** On n ≥ 1 rings, two runs are told apart by every state on S's raw form and
every Gaussian-integer effect exactly when they differ by more than a Gaussian unit. -/
theorem two_runs_told_apart_on_S (hn : 0 < n) (w w' : List (RMove n)) :
    (∀ x E, readS (sRun w x) E = readS (sRun w' x) E) ↔
      ∃ c : GaussianInt, star c * c = 1 ∧ ractZ w = c • ractZ w' := by
  rw [← two_runs_told_apart_on_tallies hn]
  simp only [readS, gaussN_sRun]
  exact read_on_S_is_read_on_tallies (fun y => ∀ E, readZ (ractZ w *ᵥ y) E = readZ (ractZ w' *ᵥ y) E)

/-- **Clause 9 read on S's raw form.** The unit is the only self-adjoint map every state on S reads as its size. -/
theorem the_certain_effect_on_S (E : Matrix (Fin n) (Fin n) GaussianInt) (hE : Eᴴ = E)
    (h : ∀ x : Fin n → ℤ × ℤ, readS x E = readS x 1) : E = 1 :=
  the_certain_effect_on_tallies_is_the_unit E hE
    ((read_on_S_is_read_on_tallies (fun y => readZ y E = sizeZ y)).mp fun x => h x)

/-- **Clause 11 read on S's raw form.** A Gaussian-integer map is positive exactly when it is self-adjoint and
every state on S reads it at least nought. -/
theorem states_on_S_determine_the_order (A : Matrix (Fin n) (Fin n) GaussianInt) :
    (A.map GaussianInt.toComplex).PosSemidef ↔ Aᴴ = A ∧ ∀ x : Fin n → ℤ × ℤ, 0 ≤ readS x A := by
  rw [states_on_tallies_determine_the_order]
  simp only [readS]
  rw [read_on_S_is_read_on_tallies (fun y => 0 ≤ readZ y A)]

/-- **K2's ends read on S's raw form.** The knock is a round, runs act on S as their maps act on tallies, and
clauses 7, 9 and 11 hold read on S. Both ways held together is not in the end: it stays a theorem of its own. -/
theorem the_K2_ends_read_on_S (hn : 0 < n) :
    (∀ x : ℤ × ℤ, gaussOf (APFOccupant.StripForm.round x) = ⟨0, 1⟩ * gaussOf x) ∧
    (∀ (w : List (RMove n)) (x : Fin n → ℤ × ℤ), gaussN (sRun w x) = ractZ w *ᵥ gaussN x) ∧
    Function.Bijective (gaussN (n := n)) ∧
    (∀ w w' : List (RMove n), (∀ x E, readS (sRun w x) E = readS (sRun w' x) E) ↔
      ∃ c : GaussianInt, star c * c = 1 ∧ ractZ w = c • ractZ w') ∧
    (∀ E : Matrix (Fin n) (Fin n) GaussianInt, Eᴴ = E → (∀ x, readS x E = readS x 1) → E = 1) ∧
    (∀ A : Matrix (Fin n) (Fin n) GaussianInt,
      (A.map GaussianInt.toComplex).PosSemidef ↔ Aᴴ = A ∧ ∀ x, 0 ≤ readS x A) :=
  ⟨a_round_read_as_one_number_is_the_knock, gaussN_sRun,
    gaussN_bijective, two_runs_told_apart_on_S hn, the_certain_effect_on_S, states_on_S_determine_the_order⟩

end APFSib.K2OnTallies

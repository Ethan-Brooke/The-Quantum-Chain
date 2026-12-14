/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_on_tallies_renaming_the_rings_is_unseen_by_the_score_the_reading_the_runs_S_the_tallies_and_K1s_score_Ns_second_ground_on_the_tallies_ends
title: On tallies, renaming the rings is unseen by the score, the reading, the runs, S, the tallies and K1's score:
 N's second ground on the tallies ends
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: MSG builder 345 (12:59), on the author's word of 12:58 ("yes"): type N's second ground on Sib's tallies
 objects, as a companion to the builder's passes 629 and 630 (Sib 415 §4). Used: this packet's tallies files (the
 adjoint of a run's map is its walk back), the S-read file and the K1 end on tallies; the master's numN and
 knockedN.
status: PROVED (standard axioms). No definitions.
statement: in words. Rename the n rings by a permutation σ: the renamed number is x ∘ σ (the new ring a carries what
 the old ring σ a carried), the renamed map is M.submatrix σ σ, the renamed tally moves each way to the renamed ring,
 and ring r is renamed σ⁻¹ r.
 1. The score scoreZ, the reading readZ, the size and the ratio reading are the same when numbers and maps are
    renamed together.
 2. K1's score on the real span, scoreT, and the reading across the knock, acrossKnockT, are the same when test and
    preparation are renamed together.
 3. A knock of ring k renamed is the knock of ring σ⁻¹ k; an exchange τ renamed is the exchange σ⁻¹ τ σ. So every
    run has a renamed run of the same length whose map is the run's map renamed, and which acts on S's raw form as
    the run acts, renamed.
 4. The class a run makes from ring r is carried to the class the renamed run makes from ring σ⁻¹ r; so is its
    cast to the real span.
 5. The score of a completed word, wordScoreZ, at ring r is the score of the renamed words at ring σ⁻¹ r.
 6. K1's identity (Linearizes) for words v, w at ring r is the same equation as for the renamed words at ring σ⁻¹ r:
    both sides agree term by term.
 7. A tally renamed has its number read in the new order; knocking commutes with renaming; the hermitian product of
    two tallies' numbers (Sib 399) is the same.
 8. Read on S: gaussN commutes with renaming, and readS is the same when the pair and the map are renamed together.
 9. The control reading fivesInTheFirstSize does see the numbering: exchanging two rings changes it. It is read by
    no end; SameRatio is unchanged by the exchange.
note: What it shows. Every object the tallies ends read (the_K2_ends_on_tallies, the_K2_ends_read_on_S and the_K1_end_on_tallies) is
 carried by renaming. The ends quantify over every number, map and run, and renaming is one to one and onto on
 each, so each end holds of the renamed objects exactly when it holds as numbered; K1's end at ring r is carried to
 ring σ⁻¹ r (6). So these ends do not read which ring is numbered first: N's second ground, typed on the objects
 that become the ends of record if the 12-to-11 landing goes ahead. What it does not show. That N is the calculus's
 own (the author's to record); anything of the grid (no tallies end reads an axis; MSG sib 416, MSG builder 346).
 The one statement found that changes when rings are renumbered is the control reading of 9, which no end reads.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K1s_end_on_tallies_the_score_read_from_tallies_numbers_meets_K1s_three_hypotheses_and_linearizes_the_occupants_score_of_a_completed_word_no_twoEnded_or_state
import Theorems.Thm_APFSib_K2_on_tallies_read_on_Ss_raw_form_a_round_is_the_knock_runs_act_as_their_maps_and_clauses_7_9_and_11_hold_read_on_S

set_option autoImplicit false

namespace APFSib.RenamingOnTallies

open APFOccupant.RingWordsSpread APFOccupant.AnyRings APFSib.K2Readout APFSib.K2OnTallies APFSib.K1OnTallies
  APFSib.K1OnRecordsOfTallies APFPaper5.K1 Matrix

variable {n : ℕ}

/-- **1. The score is unseen by renaming.** -/
theorem scoreZ_renamed (σ : Equiv.Perm (Fin n)) (x y : Fin n → GaussianInt)
    (X : Matrix (Fin n) (Fin n) GaussianInt) :
    scoreZ (x ∘ σ) (y ∘ σ) (X.submatrix σ σ) = scoreZ x y X := by
  unfold scoreZ
  have hv : X.submatrix σ σ *ᵥ (x ∘ σ) = (X *ᵥ x) ∘ σ := by
    rw [Matrix.submatrix_mulVec_equiv]; congr 2; funext i; simp
  rw [hv]
  congr 1
  simp only [dotProduct, Pi.star_apply, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => star (y i) * (X *ᵥ x) i)

/-- **1. The reading, the size and the ratio reading.** -/
theorem readZ_renamed (σ : Equiv.Perm (Fin n)) (x : Fin n → GaussianInt)
    (E : Matrix (Fin n) (Fin n) GaussianInt) : readZ (x ∘ σ) (E.submatrix σ σ) = readZ x E :=
  scoreZ_renamed σ x x E

theorem sizeZ_renamed (σ : Equiv.Perm (Fin n)) (x : Fin n → GaussianInt) : sizeZ (x ∘ σ) = sizeZ x := by
  unfold sizeZ
  rw [← readZ_renamed σ x 1, Matrix.submatrix_one_equiv]

theorem readQ_renamed (σ : Equiv.Perm (Fin n)) (x : Fin n → GaussianInt)
    (E : Matrix (Fin n) (Fin n) GaussianInt) : readQ (x ∘ σ) (E.submatrix σ σ) = readQ x E := by
  unfold readQ; rw [readZ_renamed, sizeZ_renamed]

/-- **2. K1's score on the real span, and the reading across the knock.** -/
theorem scoreT_renamed (σ : Equiv.Perm (Fin n)) (e p : Fin n → ℂ) :
    scoreT (e ∘ σ) (p ∘ σ) = scoreT e p := by
  unfold scoreT
  exact Equiv.sum_comp σ (fun i => (star (e i) * p i).re)

theorem acrossKnockT_renamed (σ : Equiv.Perm (Fin n)) (e p : Fin n → ℂ) :
    acrossKnockT (e ∘ σ) (p ∘ σ) = acrossKnockT e p := by
  unfold acrossKnockT
  exact scoreT_renamed σ e (fun i => Complex.I * p i)

/-- **3. A knock renamed is the knock of the renamed ring.** -/
theorem rmatZ_knock_renamed (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    rmatZ (RMove.knock (σ.symm k)) = (rmatZ (RMove.knock k)).submatrix σ σ := by
  simp only [rmatZ, Matrix.submatrix_diagonal_equiv]
  congr 1
  rw [Function.update_comp_equiv]
  rfl

/-- **3. An exchange renamed is the exchange conjugated by the renaming.** -/
theorem rmatZ_exch_renamed (σ τ : Equiv.Perm (Fin n)) :
    rmatZ (RMove.exch (σ⁻¹ * τ * σ)) = (rmatZ (RMove.exch τ)).submatrix σ σ := by
  refine Matrix.ext fun a b => ?_
  simp only [rmatZ, Matrix.submatrix_apply, Matrix.of_apply, Equiv.Perm.mul_apply]
  exact if_congr Equiv.Perm.eq_inv_iff_eq rfl rfl

/-- **3. On S's raw form, a knock and an exchange renamed act as the move acts, renamed.** -/
theorem sMove_knock_renamed (σ : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → ℤ × ℤ) :
    sMove (RMove.knock (σ.symm k)) (x ∘ σ) = sMove (RMove.knock k) x ∘ σ := by
  simp only [sMove]
  rw [Function.update_comp_equiv]
  simp

theorem sMove_exch_renamed (σ τ : Equiv.Perm (Fin n)) (x : Fin n → ℤ × ℤ) :
    sMove (RMove.exch (σ⁻¹ * τ * σ)) (x ∘ σ) = sMove (RMove.exch τ) x ∘ σ := by
  funext a
  simp [sMove, Equiv.Perm.mul_apply]

/-- **3. Every run has a renamed run:** the same length, its map the run's map renamed, and on S's raw form it
acts as the run acts, renamed. -/
theorem every_run_has_a_renamed_run (σ : Equiv.Perm (Fin n)) (w : List (RMove n)) :
    ∃ w' : List (RMove n), w'.length = w.length ∧ ractZ w' = (ractZ w).submatrix σ σ ∧
      ∀ x : Fin n → ℤ × ℤ, sRun w' (x ∘ σ) = sRun w x ∘ σ := by
  induction w with
  | nil => exact ⟨[], rfl, by simp [ractZ], fun x => rfl⟩
  | cons m w ih =>
    obtain ⟨w', hl, hm, hs⟩ := ih
    cases m with
    | knock k =>
      refine ⟨RMove.knock (σ.symm k) :: w', by simp [hl], ?_, fun x => ?_⟩
      · simp only [ractZ]
        rw [hm, rmatZ_knock_renamed, Matrix.submatrix_mul_equiv]
      · simp only [sRun]
        rw [hs, sMove_knock_renamed]
    | exch τ =>
      refine ⟨RMove.exch (σ⁻¹ * τ * σ) :: w', by simp [hl], ?_, fun x => ?_⟩
      · simp only [ractZ]
        rw [hm, rmatZ_exch_renamed, Matrix.submatrix_mul_equiv]
      · simp only [sRun]
        rw [hs, sMove_exch_renamed]

/-- A ring's unit number, renamed, is the renamed ring's unit number. -/
theorem single_renamed (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    (Pi.single r 1 : Fin n → GaussianInt) ∘ σ = Pi.single (σ.symm r) 1 := by
  funext a
  simp only [Function.comp_apply, Pi.single_apply, Equiv.eq_symm_apply]

/-- **4. The class a run makes from ring r is carried to the renamed run's class from ring σ⁻¹ r.** -/
theorem classZ_renamed (σ : Equiv.Perm (Fin n)) (r : Fin n) (w w' : List (RMove n))
    (hw : ractZ w' = (ractZ w).submatrix σ σ) : classZ (σ.symm r) w' = classZ r w ∘ σ := by
  unfold classZ
  rw [hw, ← single_renamed, Matrix.submatrix_mulVec_equiv]
  congr 2
  funext i; simp

theorem classT_renamed (σ : Equiv.Perm (Fin n)) (r : Fin n) (w w' : List (RMove n))
    (hw : ractZ w' = (ractZ w).submatrix σ σ) : classT (σ.symm r) w' = classT r w ∘ σ := by
  funext i
  simp only [classT, Function.comp_apply, classZ_renamed σ r w w' hw]

/-- **5. The score of a completed word at ring r is the renamed words' score at ring σ⁻¹ r.** -/
theorem wordScoreZ_renamed (σ : Equiv.Perm (Fin n)) (r : Fin n) (v w v' w' : List (RMove n))
    (hv : ractZ v' = (ractZ v).submatrix σ σ) (hw : ractZ w' = (ractZ w).submatrix σ σ) :
    wordScoreZ (σ.symm r) v' w' = wordScoreZ r v w := by
  unfold wordScoreZ
  have hb : ractZ (rwalkBack v') = (ractZ (rwalkBack v)).submatrix σ σ := by
    rw [← the_adjoint_of_a_runs_map_is_its_walk_back, ← the_adjoint_of_a_runs_map_is_its_walk_back, hv,
      Matrix.conjTranspose_submatrix]
  rw [hb, hw, Matrix.submatrix_mul_equiv, ← single_renamed, readZ_renamed]

/-- **6. K1's identity for words at ring r is the same equation as for the renamed words at ring σ⁻¹ r:** the
score of the classes and the word's score each agree. -/
theorem K1s_identity_is_carried (σ : Equiv.Perm (Fin n)) (r : Fin n) (v w v' w' : List (RMove n))
    (hv : ractZ v' = (ractZ v).submatrix σ σ) (hw : ractZ w' = (ractZ w).submatrix σ σ) :
    scoreT (classT (σ.symm r) v') (classT (σ.symm r) w') = scoreT (classT r v) (classT r w) ∧
      (wordScoreZ (σ.symm r) v' w' : ℝ) = (wordScoreZ r v w : ℝ) := by
  refine ⟨?_, by rw [wordScoreZ_renamed σ r v w v' w' hv hw]⟩
  rw [classT_renamed σ r v v' hv, classT_renamed σ r w w' hw, scoreT_renamed]

/-- **7. A renamed tally's number is read in the new order.** -/
theorem numN_renamed (σ : Equiv.Perm (Fin n)) (t : WayN n → ℤ) :
    numN (fun v : WayN n => t (σ v.1, v.2)) = numN t ∘ σ := rfl

/-- **7. Knocking commutes with renaming.** -/
theorem knockedN_renamed (σ : Equiv.Perm (Fin n)) (t : WayN n → ℤ) :
    knockedN (fun v : WayN n => t (σ v.1, v.2)) = fun v : WayN n => knockedN t (σ v.1, v.2) := rfl

/-- **7. The hermitian product of two tallies' numbers is unseen by renaming.** -/
theorem tallyHerm_renamed (σ : Equiv.Perm (Fin n)) (t t' : WayN n → ℤ) :
    tallyHerm (fun v : WayN n => t (σ v.1, v.2)) (fun v : WayN n => t' (σ v.1, v.2)) = tallyHerm t t' := by
  unfold tallyHerm
  rw [numN_renamed, numN_renamed]
  exact Equiv.sum_comp σ (fun k => star (numN t k) * numN t' k)

/-- **8. Read on S: gaussN commutes with renaming, and readS is unseen.** -/
theorem gaussN_renamed (σ : Equiv.Perm (Fin n)) (x : Fin n → ℤ × ℤ) : gaussN (x ∘ σ) = gaussN x ∘ σ := rfl

theorem readS_renamed (σ : Equiv.Perm (Fin n)) (x : Fin n → ℤ × ℤ)
    (E : Matrix (Fin n) (Fin n) GaussianInt) : readS (x ∘ σ) (E.submatrix σ σ) = readS x E := by
  unfold readS
  rw [gaussN_renamed, readZ_renamed]

/-- **9. The control reading sees the numbering:** exchanging the two rings changes it. -/
theorem the_control_reading_sees_the_numbering :
    ∃ x : Fin 2 → GaussianInt, fivesInTheFirstSize (x ∘ Equiv.swap 0 1) ≠ fivesInTheFirstSize x := by
  refine ⟨![⟨2, 1⟩, 1], ?_⟩
  have h5 : (Zsqrtd.norm (⟨2, 1⟩ : GaussianInt)).natAbs = 5 := by decide
  have h1 : (Zsqrtd.norm (1 : GaussianInt)).natAbs = 1 := by decide
  simp only [fivesInTheFirstSize, Function.comp_apply, Equiv.swap_apply_left, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  rw [h5, h1, Nat.factorization_one, Nat.Prime.factorization_self Nat.prime_five]
  decide

/-- **9. SameRatio is unchanged by exchanging the two rings.** -/
theorem the_same_ratio_is_unseen_by_the_exchange (x y : Fin 2 → GaussianInt) :
    SameRatio (x ∘ Equiv.swap 0 1) (y ∘ Equiv.swap 0 1) ↔ SameRatio x y := by
  simp only [SameRatio, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  constructor <;> intro h <;> linear_combination -h

/-- **N's second ground on the tallies ends.** Renaming the rings carries every object the tallies ends read:
the score, the reading, the size, K1's score and the reading across the knock, the runs (with their action on S),
the classes, the score of a completed word and the tallies. -/
theorem which_ring_is_numbered_first_is_unread_by_the_tallies_ends (σ : Equiv.Perm (Fin n)) :
    (∀ x y X, scoreZ (x ∘ σ) (y ∘ σ) (X.submatrix σ σ) = scoreZ x y X) ∧
    (∀ x, sizeZ (x ∘ σ) = sizeZ x) ∧
    (∀ e p, scoreT (e ∘ σ) (p ∘ σ) = scoreT e p ∧ acrossKnockT (e ∘ σ) (p ∘ σ) = acrossKnockT e p) ∧
    (∀ w : List (RMove n), ∃ w' : List (RMove n), w'.length = w.length ∧
      ractZ w' = (ractZ w).submatrix σ σ ∧ ∀ x : Fin n → ℤ × ℤ, sRun w' (x ∘ σ) = sRun w x ∘ σ) ∧
    (∀ (r : Fin n) (v w v' w' : List (RMove n)), ractZ v' = (ractZ v).submatrix σ σ →
      ractZ w' = (ractZ w).submatrix σ σ →
      classT (σ.symm r) w' = classT r w ∘ σ ∧ wordScoreZ (σ.symm r) v' w' = wordScoreZ r v w) ∧
    (∀ t t' : WayN n → ℤ, numN (fun v : WayN n => t (σ v.1, v.2)) = numN t ∘ σ ∧
      tallyHerm (fun v : WayN n => t (σ v.1, v.2)) (fun v : WayN n => t' (σ v.1, v.2)) = tallyHerm t t') ∧
    (∀ x E, readS (x ∘ σ) (E.submatrix σ σ) = readS x E) :=
  ⟨scoreZ_renamed σ, sizeZ_renamed σ, fun e p => ⟨scoreT_renamed σ e p, acrossKnockT_renamed σ e p⟩,
    every_run_has_a_renamed_run σ,
    fun r v w v' w' hv hw => ⟨classT_renamed σ r w w' hw, wordScoreZ_renamed σ r v w v' w' hv hw⟩,
    fun t t' => ⟨numN_renamed σ t, tallyHerm_renamed σ t t'⟩, readS_renamed σ⟩

end APFSib.RenamingOnTallies

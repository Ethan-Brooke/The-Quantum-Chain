/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 335, 2026-12-01; not gated, not reviewed)
name: APFOne_a_score_that_meets_the_parallelogram_law_is_the_form_of_one_symmetric_table_on_whole_number_coordinates_so_on_a_joint_it_is_the_hinges_form
title: A score that meets the parallelogram law is the form of one symmetric table on whole-number coordinates; so on
 a joint it is the hinge's form, and rows 267 and 268 need the law in place of a table
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 18:38 Pacific: "Yes", to this seat's question "Should I type the
 parallelogram-to-table proof (point 2) in Lean on the four-integer numbers?", after his question of 18:34 for a
 simple proof in the literature. Jordan and von Neumann (1935); Kurepa, on the quadratic functional equation. Sib's
 L1 table, rows 1 and 2. Sib's hinge (APFSib.Score: form8, Symm8, ofCoords8, the four conditions) and her rows 267
 and 268 (APFSib.ScoreShareThm, APFSib.ScoreShareK1Thm). The author's ruling of 2026-11-14, "jointness stops at
 pairs", and its record.
status: PROVED, from the files named.
statement: in words. The parallelogram law for a score q: q (a + b) + q (a - b) = 2 q a + 2 q b.
 1. (q_zero, q_neg) Under the law the score of nought is nought and a thing and its opposite score alike.
 2. (nothing_three_way) Under the law a score of three summed is fixed by the scores of its pairs and singles.
 3. (the_parallelogram_law_gives_a_symmetric_biadditive_form) On any group whose sums do not depend on order, a
    score that meets the law is the diagonal of a symmetric form that adds in each place.
 4. (the_parallelogram_law_on_coordinates_gives_a_symmetric_table) On whole-number coordinates it is the form
    of a symmetric table.
 5. (the_symmetric_table_is_fixed_by_its_score) Two symmetric tables with one score are one table.
 6. (every_tables_score_satisfies_the_parallelogram_law) Conversely, every table's form meets the law.
 7. (on_a_joint_the_parallelogram_law_gives_the_hinges_form_with_a_symmetric_table) A score on joints that meets
    the law on the joint's eight whole-number coordinates is the hinge's form8 of a symmetric table.
 8. (with_the_parallelogram_law_a_score_on_joints_meeting_the_hinges_other_three_conditions_gives_the_worlds_weight)
    Row 267 with the law in place of a symmetric table.
 9. (with_the_parallelogram_law_a_score_on_joints_kept_by_the_quarter_turn_that_agrees_with_K1_on_pairs_gives_the_worlds_weight)
    Row 268 with the law in place of a symmetric table.
note: The law is a hypothesis. Nothing here derives it from the six inputs or carries a score on records to one on
 numbers. What it changes: rows 267 and 268 asked for a table and its symmetry (the L1 table's rows 1 and 2); they
 now need the law alone, the symmetry coming with it. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged. Nothing here says a score is a probability.
-/
import Theorems.Thm_APFSib_a_symmetric_score_on_a_joint_that_the_common_quarter_turn_keeps_and_that_agrees_with_K1_on_pairs_read_together_gives_the_share_the_far_ends_trace_rule_is_proved_of

set_option autoImplicit false

namespace APFOne.ParallelogramThm

section General

variable {M : Type} [AddCommGroup M] (q : M → ℝ)

theorem q_zero (hP : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) : q 0 = 0 := by
  have h := hP 0 0
  simp only [add_zero, sub_zero] at h
  linarith

theorem q_neg (hP : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) (a : M) : q (-a) = q a := by
  have h := hP 0 a
  rw [zero_add, zero_sub, q_zero q hP] at h
  linarith

/-- **Nothing three-way.** Under the parallelogram law, a score of three summed is fixed by its scores of
pairs and of singles. -/
theorem nothing_three_way (hP : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) (a b c : M) :
    q (a + b + c) + q a + q b + q c = q (a + b) + q (a + c) + q (b + c) := by
  have h1 := hP (a + b) c
  have h2 := hP (a + c) b
  have h4 := hP a (b - c)
  have h5 := hP b c
  rw [show a + c + b = a + b + c by abel] at h2
  rw [show a + (b - c) = a + b - c by abel, show a - (b - c) = a + c - b by abel] at h4
  linarith

/-- **The parallelogram law gives a symmetric biadditive form whose diagonal is the score.** -/
theorem the_parallelogram_law_gives_a_symmetric_biadditive_form
    (hP : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) :
    ∃ B : M →+ M →+ ℝ, (∀ a b, B a b = B b a) ∧ ∀ a, B a a = q a := by
  refine ⟨AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => (q (a + b) - q a - q b) / 2)
    (fun b c => ?_)) (fun a b => ?_), fun a b => ?_, fun a => ?_⟩
  · have h := nothing_three_way q hP a b c
    rw [show a + (b + c) = a + b + c by abel]
    linarith
  · ext c
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
    have h := nothing_three_way q hP a b c
    linarith
  · simp only [AddMonoidHom.mk'_apply, add_comm a b]
    ring
  · simp only [AddMonoidHom.mk'_apply]
    have h := hP a a
    rw [sub_self, q_zero q hP] at h
    linarith

end General

section Coordinates

/-- **On whole-number coordinates, the parallelogram law gives a symmetric table.** A score on `Fin n → ℤ` that
satisfies the parallelogram law is `∑ i j, v i * G i j * v j` for a symmetric table `G`. -/
theorem the_parallelogram_law_on_coordinates_gives_a_symmetric_table {n : ℕ} (q : (Fin n → ℤ) → ℝ)
    (hP : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) :
    ∃ G : Fin n → Fin n → ℝ, (∀ i j, G i j = G j i) ∧
      ∀ v : Fin n → ℤ, q v = ∑ i, ∑ j, (v i : ℝ) * G i j * (v j : ℝ) := by
  obtain ⟨B, hS, hD⟩ := the_parallelogram_law_gives_a_symmetric_biadditive_form q hP
  refine ⟨fun i j => B (Pi.single i 1) (Pi.single j 1), fun i j => hS _ _, fun v => ?_⟩
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℤ) : Fin n → ℤ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hB : ∀ (k l : ℤ) (x y : Fin n → ℤ), B (k • x) (l • y) = (k : ℝ) * (l : ℝ) * B x y := by
    intro k l x y
    rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply, zsmul_eq_mul, zsmul_eq_mul]
    ring
  rw [← hD v]
  conv_lhs => rw [hv]
  simp only [map_sum, AddMonoidHom.finsetSum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hB]
  ring

/-- **The table is fixed by the score.** Two symmetric tables with the same score on whole-number coordinates
are the same. -/
theorem the_symmetric_table_is_fixed_by_its_score {n : ℕ} (G G' : Fin n → Fin n → ℝ)
    (hG : ∀ i j, G i j = G j i) (hG' : ∀ i j, G' i j = G' j i)
    (h : ∀ v : Fin n → ℤ, ∑ i, ∑ j, (v i : ℝ) * G i j * (v j : ℝ) = ∑ i, ∑ j, (v i : ℝ) * G' i j * (v j : ℝ))
    (i j : Fin n) : G i j = G' i j := by
  have hs : ∀ (H : Fin n → Fin n → ℝ) (a b : Fin n),
      ∑ k, ∑ l, ((Pi.single a (1 : ℤ) + Pi.single b 1 : Fin n → ℤ) k : ℝ) * H k l *
        ((Pi.single a (1 : ℤ) + Pi.single b 1 : Fin n → ℤ) l : ℝ) = H a a + H a b + H b a + H b b := by
    intro H a b
    simp only [Pi.add_apply, Int.cast_add, Pi.single_apply]
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    simp
    ring
  have hsing : ∀ (H : Fin n → Fin n → ℝ) (a : Fin n),
      ∑ k, ∑ l, ((Pi.single a (1 : ℤ) : Fin n → ℤ) k : ℝ) * H k l * ((Pi.single a (1 : ℤ) : Fin n → ℤ) l : ℝ)
        = H a a := by
    intro H a
    simp [Pi.single_apply]
  have e1 := h (Pi.single i 1 + Pi.single j 1)
  have e2 := h (Pi.single i 1)
  have e3 := h (Pi.single j 1)
  rw [hs, hs] at e1
  rw [hsing, hsing] at e2 e3
  rw [hG j i, hG' j i] at e1
  linarith

/-- **Conversely, every table's score satisfies the parallelogram law.** -/
theorem every_tables_score_satisfies_the_parallelogram_law {n : ℕ} (G : Fin n → Fin n → ℝ) (a b : Fin n → ℤ) :
    ∑ i, ∑ j, ((a + b) i : ℝ) * G i j * ((a + b) j : ℝ) + ∑ i, ∑ j, ((a - b) i : ℝ) * G i j * ((a - b) j : ℝ) =
      2 * ∑ i, ∑ j, (a i : ℝ) * G i j * (a j : ℝ) + 2 * ∑ i, ∑ j, (b i : ℝ) * G i j * (b j : ℝ) := by
  simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Coordinates

section Joint

open APFSib.Score

/-- **On a joint, the parallelogram law gives the hinge's form with a symmetric table.** A score on joints that
satisfies the parallelogram law on the joint's eight whole-number coordinates is `form8 G J J` for a symmetric
table `G`. -/
theorem on_a_joint_the_parallelogram_law_gives_the_hinges_form_with_a_symmetric_table
    (s : APFPaper6.TwoWays.Joint2 → ℝ)
    (hP : ∀ a b : Fin 8 → ℤ,
      s (ofCoords8 (a + b)) + s (ofCoords8 (a - b)) = 2 * s (ofCoords8 a) + 2 * s (ofCoords8 b)) :
    ∃ G : Fin 8 → Fin 8 → ℝ, Symm8 G ∧ ∀ J, s J = form8 G J J := by
  obtain ⟨G, hG, hq⟩ :=
    the_parallelogram_law_on_coordinates_gives_a_symmetric_table (fun v => s (ofCoords8 v)) hP
  refine ⟨G, hG, fun J => ?_⟩
  have e := hq ![J.1.r, J.1.x, J.1.y, J.1.z, J.2.r, J.2.x, J.2.y, J.2.z]
  have hJ : ofCoords8 ![J.1.r, J.1.x, J.1.y, J.1.z, J.2.r, J.2.x, J.2.y, J.2.z] = J := rfl
  simp only [hJ] at e
  rw [e]
  unfold form8 APFPaper5.K1.tableForm
  have hc : ∀ i, (((![J.1.r, J.1.x, J.1.y, J.1.z, J.2.r, J.2.x, J.2.y, J.2.z] : Fin 8 → ℤ) i : ℤ) : ℝ) =
      coords8 J i := by
    intro i
    fin_cases i <;> rfl
  simp only [hc]

end Joint

section Shares

open APFSib.Score APFSib.MTree APFSib.ResWorld APFSib.Fragment APFSib.JointBridge APFSib.JointFrag
  APFSib.ScoreShare

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s0 : Fin 4 → S}

/-- **Row 267 with the parallelogram law in place of a symmetric table.** A score on joints that satisfies the
parallelogram law on the joint's eight coordinates is the hinge's form of a symmetric table; and if that table
is kept by the common quarter turn, holds the corners apart and is `c` at each corner's unit with `c` not
nought, the share it gives every effect of the joint on every mixture is the world's weight. -/
theorem with_the_parallelogram_law_a_score_on_joints_meeting_the_hinges_other_three_conditions_gives_the_worlds_weight
    (s : APFPaper6.TwoWays.Joint2 → ℝ)
    (hP : ∀ a b : Fin 8 → ℤ,
      s (ofCoords8 (a + b)) + s (ofCoords8 (a - b)) = 2 * s (ofCoords8 a) + 2 * s (ofCoords8 b)) :
    ∃ G : Fin 8 → Fin 8 → ℝ, Symm8 G ∧ (∀ J, s J = form8 G J J) ∧
      ∀ c : ℝ, KeptByTheCommonQuarterTurn8 G → CornersApart8 G → CornerUnits8 G c → c ≠ 0 →
        ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)),
          scoreShare G σ x = jointWeight σ x := by
  obtain ⟨G, hG, hs⟩ := on_a_joint_the_parallelogram_law_gives_the_hinges_form_with_a_symmetric_table s hP
  exact ⟨G, hG, hs, fun c hJ hA hC hc σ x =>
    APFSib.ScoreShareThm.with_meetings_read_the_share_a_forced_score_gives_is_the_worlds_weight
      G c hG hJ hA hC hc σ x⟩

/-- **Row 268 with the parallelogram law in place of a symmetric table.** The same, with agreement with K1 on
pairs read together at a cost `eps` not nought in place of the corner conditions. -/
theorem with_the_parallelogram_law_a_score_on_joints_kept_by_the_quarter_turn_that_agrees_with_K1_on_pairs_gives_the_worlds_weight
    (s : APFPaper6.TwoWays.Joint2 → ℝ)
    (hP : ∀ a b : Fin 8 → ℤ,
      s (ofCoords8 (a + b)) + s (ofCoords8 (a - b)) = 2 * s (ofCoords8 a) + 2 * s (ofCoords8 b)) :
    ∃ G : Fin 8 → Fin 8 → ℝ, Symm8 G ∧ (∀ J, s J = form8 G J J) ∧
      ∀ eps : ℝ, KeptByTheCommonQuarterTurn8 G → K1OnPairs8 G eps → eps ≠ 0 →
        ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)),
          scoreShare G σ x = jointWeight σ x := by
  obtain ⟨G, hG, hs⟩ := on_a_joint_the_parallelogram_law_gives_the_hinges_form_with_a_symmetric_table s hP
  exact ⟨G, hG, hs, fun eps hJ hK heps σ x =>
    APFSib.ScoreShareK1Thm.with_meetings_read_the_share_of_a_score_that_agrees_with_k1_on_pairs_is_the_worlds_weight
      G eps hG hJ hK heps σ x⟩

end Shares

end APFOne.ParallelogramThm

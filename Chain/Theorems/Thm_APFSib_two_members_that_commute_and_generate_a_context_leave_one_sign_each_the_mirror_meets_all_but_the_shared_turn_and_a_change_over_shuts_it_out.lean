/-
name: APFSib_two_members_that_commute_and_generate_a_context_leave_one_sign_each_the_mirror_meets_all_but_the_shared_turn_and_a_change_over_shuts_it_out
title: Two members that commute and generate a context leave one sign each, the mirror meets all but the shared turn, and a change-over shuts it out
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K4 on the rebuilt occupant, Closet 6467fb5fa, 22 December 2026, on the author's word to him of 12:08, "We got k3. Let's roll on k4!";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. all_that_is_left_is_one_sign_each: let two members' readouts lie in a context's, commute, keep doing nothing, and generate it. Then each member's
    quarter turn is the context's or its reverse.
 2. with_one_turn_there_is_one_composite: if both are the context's, it has just m times n rings and is row 4268's composite in other coordinates.
 3. the_mirror_meets_every_other_clause: each knock of the second done as a knock back is run natively, meets clauses 25, 26 and 28, and fails 27.
 4. the_change_over_is_one_exchange_of_rings; a_change_over_leaves_one_way_round; the_mirror_has_no_change_over.
note: So clause 27 does not follow from the others. For two occupants at one place nothing here says which of the two is done: that is P10, which stays
 counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoMembersThatCommuteAndGenerateAContextTheSecondMemberReadTheOtherWayRoundAndTheTwoChangedOver
import Theorems.Thm_APFSib_the_two_members_readouts_commute_share_one_quarter_turn_and_generate_every_readout_and_the_composite_is_the_whole_complex_tensor_product
import Definitions.Def_APFSib_FormalSumsOfAMembersRunsDoneOnTheContextOneMembersRunsAfterTheOthersAndFamiliesTakenPairByPair

set_option autoImplicit false

namespace APFSib.K4OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

open scoped Kronecker TensorProduct

variable {m n N : ℕ}

/-- A member's quarter turn, in the context, is the context's quarter turn times one sign. -/
theorem a_turn_is_the_contexts_or_its_reverse (hN : 1 ≤ N) (jA : Matrix (Fin m) (Fin m) ℂ →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (jB : Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ) (h : Together jA jB) :
    jA (Complex.I • 1) = Complex.I • 1 ∨ jA (Complex.I • 1) = -(Complex.I • 1) := by
  have c : ∀ Z : Matrix (Fin N) (Fin N) ℂ, Commute (jA (Complex.I • 1)) Z := by
    have t : Algebra.adjoin ℝ (Set.range jA ∪ Set.range jB) ≤ Subalgebra.centralizer ℝ {jA (Complex.I • 1)} := by
      refine Algebra.adjoin_le ?_
      rintro _ (⟨X, rfl⟩ | ⟨Y, rfl⟩) <;> rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff] <;> rintro _ rfl
      · rw [← map_mul, ← map_mul]; simp
      · exact h.commute _ _
    intro Z
    have := t (h.generate ▸ (Algebra.mem_top : Z ∈ ⊤))
    exact (Subalgebra.mem_centralizer_iff ℝ).1 this _ rfl
  obtain ⟨z, hz⟩ := Matrix.mem_range_scalar_of_commute_single fun i j _ => (c (Matrix.single i j 1)).symm
  have hz' : jA (Complex.I • 1) = z • 1 := by rw [← hz, scalar_apply, smul_one_eq_diagonal]
  have sq : jA (Complex.I • 1) * jA (Complex.I • 1) = -1 := by
    rw [← map_mul, smul_mul_smul_comm, Complex.I_mul_I, one_mul, neg_smul, one_smul, map_neg, map_one]
  have q : z * z = -1 := by
    rw [hz', smul_mul_smul_comm, one_mul] at sq
    simpa using congrFun (congrFun sq ⟨0, hN⟩) ⟨0, hN⟩
  have f : (z - Complex.I) * (z + Complex.I) = 0 := by linear_combination q - Complex.I_mul_I
  rcases mul_eq_zero.1 f with f | f
  · exact Or.inl (by rw [hz', sub_eq_zero.1 f])
  · exact Or.inr (by rw [hz', eq_neg_of_add_eq_zero_left f, neg_smul])

theorem Together.symm {jA : Matrix (Fin m) (Fin m) ℂ →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {jB : Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ} (h : Together jA jB) : Together jB jA :=
  ⟨fun X Y => (h.commute Y X).symm, by rw [Set.union_comm]; exact h.generate⟩

/-- **14. All that is left is one sign for each member.** -/
theorem all_that_is_left_is_one_sign_each (hN : 1 ≤ N) (jA : Matrix (Fin m) (Fin m) ℂ →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (jB : Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ) (h : Together jA jB) :
    (jA (Complex.I • 1) = Complex.I • 1 ∨ jA (Complex.I • 1) = -(Complex.I • 1)) ∧
      (jB (Complex.I • 1) = Complex.I • 1 ∨ jB (Complex.I • 1) = -(Complex.I • 1)) :=
  ⟨a_turn_is_the_contexts_or_its_reverse hN jA jB h, a_turn_is_the_contexts_or_its_reverse hN jB jA h.symm⟩

theorem overC_apply (j : Matrix (Fin m) (Fin m) ℂ →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ) (hj) (X) : overC j hj X = j X := rfl

/-- **15. With the turn the same way round, there is one composite.** Any two members so placed, each member's quarter turn
being the context's, take exactly `m * n` rings, and one equivalence of algebras carries file 2's composite to theirs,
member for member. If their maps keep walking back, so does it. -/
theorem with_one_turn_there_is_one_composite (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (jA : Matrix (Fin m) (Fin m) ℂ →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ) (jB : Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (h : Together jA jB) (hA : jA (Complex.I • 1) = Complex.I • 1) (hB : jB (Complex.I • 1) = Complex.I • 1) :
    N = m * n ∧ ∃ Ψ : Matrix (Fin (m * n)) (Fin (m * n)) ℂ ≃ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ,
      (∀ X, Ψ (inFirst n X) = jA X) ∧ (∀ Y, Ψ (inSecond m Y) = jB Y) ∧
      ((∀ X, jA Xᴴ = (jA X)ᴴ) → (∀ Y, jB Yᴴ = (jB Y)ᴴ) → ∀ Z, Ψ Zᴴ = (Ψ Z)ᴴ) := by
  obtain ⟨Φ, hΦ⟩ := the_composite_is_the_tensor_product (m := m) (n := n)
  let f : Matrix (Fin m) (Fin m) ℂ ⊗[ℂ] Matrix (Fin n) (Fin n) ℂ →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    Algebra.TensorProduct.lift (overC jA hA) (overC jB hB) fun X Y => h.commute X Y
  have hf : ∀ X Y, f (X ⊗ₜ Y) = jA X * jB Y := fun X Y => Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have onto : Function.Surjective f := by
    have t : Algebra.adjoin ℝ (Set.range jA ∪ Set.range jB) ≤ (f.range).restrictScalars ℝ := by
      refine Algebra.adjoin_le ?_
      rintro _ (⟨X, rfl⟩ | ⟨Y, rfl⟩)
      · exact ⟨X ⊗ₜ 1, by show f _ = _; rw [hf, map_one, mul_one]⟩
      · exact ⟨1 ⊗ₜ Y, by show f _ = _; rw [hf, map_one, one_mul]⟩
    intro Z
    exact t (h.generate ▸ Algebra.mem_top)
  let g : Matrix (Fin (m * n)) (Fin (m * n)) ℂ →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ := f.comp Φ.symm.toAlgHom
  have gonto : Function.Surjective g := onto.comp Φ.symm.surjective
  have : Nonempty (Fin (m * n)) := ⟨⟨0, Nat.mul_pos hm hn⟩⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have gone : Function.Injective g := g.toRingHom.injective
  let Ψ := AlgEquiv.ofBijective g ⟨gone, gonto⟩
  have hΨ : ∀ X Y, Ψ (inFirst n X * inSecond m Y) = jA X * jB Y := fun X Y => by
    show f (Φ.symm _) = _
    rw [← hΦ, Φ.symm_apply_apply, hf]
  refine ⟨?_, Ψ, fun X => ?_, fun Y => ?_, fun sA sB Z => ?_⟩
  · have d := Ψ.toLinearEquiv.finrank_eq
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at d
    exact (Nat.mul_self_inj.1 d).symm
  · have := hΨ X 1; rwa [map_one, map_one, mul_one, mul_one] at this
  · have := hΨ 1 Y; rwa [map_one, map_one, one_mul, one_mul] at this
  · obtain ⟨t, rfl⟩ := Φ.surjective Z
    induction t with
    | zero => simp
    | tmul X Y =>
        have : (inFirst n X * inSecond m Y)ᴴ = inFirst n Xᴴ * inSecond m Yᴴ := by
          rw [conjTranspose_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose, ← map_star, ← map_star]
          exact (clause_25_they_commute _ _).symm
        rw [hΦ, this, hΨ, hΨ, conjTranspose_mul, ← sA, ← sB]
        exact h.commute _ _
    | add a b ha hb => rw [map_add, conjTranspose_add, map_add, ha, hb, map_add, conjTranspose_add]

theorem inMirror_apply (Y : Matrix (Fin n) (Fin n) ℂ) : inMirror m Y = inSecond m (Y.map (starRingEnd ℂ)) := rfl

theorem ract_knockedBack (w : List (RMove n)) : ract (knockedBack w) = (ract w).map (starRingEnd ℂ) := by
  induction w with
  | nil => ext i j; by_cases h : i = j <;> simp [knockedBack, ract, h]
  | cons k w ih =>
      have s : ract (knockedBack (k :: w)) = ract (match k with
          | .knock k => [.knock k, .knock k, .knock k]
          | .exch σ => [.exch σ]) * ract (knockedBack w) := by
        rw [← ract_app]; rfl
      rw [s, ih, ract, Matrix.map_mul]
      congr 1
      cases k with
      | knock k =>
          simp only [ract, rmat, APFOccupant.RingWords.D, mul_one, diagonal_mul_diagonal]
          rw [diagonal_map (map_zero _)]
          congr 1; funext r
          by_cases hr : r = k
          · subst hr; simp
          · simp [Function.update, hr]
      | exch σ => ext i j; simp only [ract, rmat, mul_one, P, of_apply, map_apply]; split_ifs <;> simp

/-- **16. The mirror meets every clause but the turn.** It is run natively: each knock of the second member is done as a
knock back. It keeps doing nothing, commutes with the first member's readouts, and with them makes every readout of the
context. The second's quarter turn is then the context's reversed. So clause 27 is not a consequence of the others. -/
theorem the_mirror_meets_every_other_clause (hN : 1 ≤ m * n) :
    (∀ w : List (RMove n), inMirror m (ract w) = ract (secondRun m (knockedBack w))) ∧
      Together ((inFirst (m := m) n).toAlgHom.restrictScalars ℝ) (inMirror (n := n) m) ∧
      (∀ Y : Matrix (Fin n) (Fin n) ℂ, inMirror m Yᴴ = (inMirror m Y)ᴴ) ∧
      inMirror (n := n) m (Complex.I • 1) = -(Complex.I • 1) ∧ inMirror (n := n) m (Complex.I • 1) ≠ Complex.I • 1 := by
  have one : inMirror (n := n) m (Complex.I • 1) = -(Complex.I • 1) := by
    have : ((Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).map (starRingEnd ℂ)) = -(Complex.I • 1) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [inMirror_apply, this, map_neg, clause_27_one_turn.2]
  refine ⟨fun w => by rw [inMirror_apply, (a_members_run_in_the_context [] _).2, ract_knockedBack], ⟨fun X Y => ?_, ?_⟩, fun Y => ?_, one, ?_⟩
  · exact clause_25_they_commute X _
  · have r : Set.range (inMirror (n := n) m) = Set.range (inSecond (n := n) m) := by
      ext Z
      constructor
      · rintro ⟨Y, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨Y, rfl⟩
        exact ⟨Y.map (starRingEnd ℂ), by rw [inMirror_apply]; congr 1; ext; simp⟩
    rw [r]; exact clause_28_they_generate
  · rw [inMirror_apply, inMirror_apply, ← star_eq_conjTranspose (inSecond m _), ← map_star, star_eq_conjTranspose]
    congr 1
  · rw [one]
    intro h
    have := congrFun (congrFun h ⟨0, hN⟩) ⟨0, hN⟩
    have := congrArg Complex.im this
    simp at this; norm_num at this

/-- **17. The change-over is one exchange of rings,** which keeps every number and changes only the rings' names. It takes
the pair `a, b` to the pair `b, a`, and each member's step to the other's. -/
theorem the_change_over_is_one_exchange_of_rings (a b : Outs n) (h : Hold n) (q : Outs (n * n)) :
    (changeOver n).act (across a b) = across b a ∧
      (changeOver n).act ((firsts n h).act q) = (seconds n h).act ((changeOver n).act q) := by
  have r : ∀ (q : Outs (n * n)) i j, phases ((changeOver n).act q) (ringAt (i, j)) = phases q (ringAt (j, i)) := by
    intro q i j
    rw [unit_of_a_hold]
    simp [changeOver, unitOf, -finProdFinEquiv_apply_val]
  constructor <;> refine alike_ring_by_ring fun i j => ?_
  · rw [r, a_pair_reads_the_product, a_pair_reads_the_product, mul_comm]
  · rw [r, firsts_reads, seconds_reads, r]

/-- **18. A change-over inside the context leaves one way round.** Let the two members be placed as clauses 25, 26 and 28
ask. If some readout of the context that can be undone takes the first member's readouts to the second's, the two quarter
turns are the same: both the context's, or both its reverse. So the mirror has no change-over inside the context. -/
theorem a_change_over_leaves_one_way_round (hN : 1 ≤ N) (jA jB : Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (h : Together jA jB) (V W : Matrix (Fin N) (Fin N) ℂ) (hV : V * W = 1) (sw : ∀ X, V * jA X = jB X * V) :
    jA (Complex.I • 1) = jB (Complex.I • 1) := by
  have key : jB (Complex.I • 1) = V * jA (Complex.I • 1) * W := by rw [sw, mul_assoc, hV, mul_one]
  rw [key]
  rcases a_turn_is_the_contexts_or_its_reverse hN jA jB h with e | e <;> rw [e]
  · rw [mul_smul_comm, mul_one, smul_mul_assoc, hV]
  · rw [mul_neg, mul_smul_comm, mul_one, neg_mul, smul_mul_assoc, hV]

theorem the_mirror_has_no_change_over (hn : 1 ≤ n) (V W : Matrix (Fin (n * n)) (Fin (n * n)) ℂ) (hV : V * W = 1) :
    ¬∀ X : Matrix (Fin n) (Fin n) ℂ, V * inFirst n X = inMirror n X * V := fun sw => by
  have hN : 1 ≤ n * n := Nat.mul_pos hn hn
  obtain ⟨_, t, _, _, ne⟩ := the_mirror_meets_every_other_clause (m := n) (n := n) hN
  exact ne ((a_change_over_leaves_one_way_round hN _ _ t V W hV sw).symm.trans clause_27_one_turn.1)

end APFSib.K4OnTheOccupant

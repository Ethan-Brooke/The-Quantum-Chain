/-
name: APFSib_the_two_members_readouts_commute_share_one_quarter_turn_and_generate_every_readout_and_the_composite_is_the_whole_complex_tensor_product
title: The two members' readouts commute, share one quarter turn and generate every readout, and the composite is the whole complex tensor product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K4 on the rebuilt occupant, Closet 6467fb5fa, 22 December 2026, on the author's word to him of 12:08, "We got k3. Let's roll on k4!";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. the_embeddings_pass_to_the_merged_classes: a sum of a member's runs is null for the member exactly when it is null in the context.
 2. clause_25_they_commute, clause_27_one_turn.
 3. clause_28_they_generate, as a real algebra; clause_28_by_actual_runs: every readout with Gaussian whole entries, taken four times, is the number of a
    family of runs, each a run of one member and a run of the other.
 4. the_composite_is_the_tensor_product.
 5. whatever_it_holds_is_a_sum_of_pairs: any family of readings of the context, drawn twice, reads as a family of pairs.
note: The clauses are those of Paper 5, Supplement v7.33, lines 3057 to 3062. K4 is not marked discharged by this row. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_FormalSumsOfAMembersRunsDoneOnTheContextOneMembersRunsAfterTheOthersAndFamiliesTakenPairByPair
import Theorems.Thm_APFSib_a_context_of_m_times_n_held_rings_read_as_two_members_each_steps_by_one_step_of_it_in_either_order_and_one_knock_of_either_is_its_one_knock
import Definitions.Def_APFSib_TwoMembersOfOneContextAPairAsOneReadingAndEachMembersStepsRunsAndReadoutsDoneAtEveryRingOfTheOther

set_option autoImplicit false

namespace APFSib.K4OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

open scoped Kronecker TensorProduct

variable {m n : ℕ}

theorem run_nil : run ([] : List (RMove n)) = 1 := rfl

theorem liftFirst_run (w : List (RMove m)) : liftFirst n (run w) = run (firstRun n w) := by
  unfold liftFirst run
  rw [MonoidAlgebra.lift_of]
  induction w with
  | nil => rfl
  | cons k w ih =>
      rw [show (FreeMonoid.ofList (k :: w)) = FreeMonoid.of k * FreeMonoid.ofList w from rfl, map_mul, ih, FreeMonoid.lift_eval_of]
      exact (run_append _ _).symm

theorem liftSecond_run (w : List (RMove n)) : liftSecond m (run w) = run (secondRun m w) := by
  unfold liftSecond run
  rw [MonoidAlgebra.lift_of]
  induction w with
  | nil => rfl
  | cons k w ih =>
      rw [show (FreeMonoid.ofList (k :: w)) = FreeMonoid.of k * FreeMonoid.ofList w from rfl, map_mul, ih, FreeMonoid.lift_eval_of]
      exact (run_append _ _).symm

theorem mat_liftFirst (X : Formal m) : mat (m * n) (liftFirst n X) = inFirst n (mat m X) := by
  induction every_formal_sum_is_of_runs X using Submodule.span_induction with
  | mem Y h => obtain ⟨w, rfl⟩ := h; rw [liftFirst_run, mat_run, mat_run, (a_members_run_in_the_context w []).1]
  | zero => simp
  | add Y Z _ _ hY hZ => simp only [map_add, hY, hZ]
  | smul r Y _ hY =>
      rw [map_smul, map_smul, hY, map_smul, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]

theorem mat_liftSecond (X : Formal n) : mat (m * n) (liftSecond m X) = inSecond m (mat n X) := by
  induction every_formal_sum_is_of_runs X using Submodule.span_induction with
  | mem Y h => obtain ⟨w, rfl⟩ := h; rw [liftSecond_run, mat_run, mat_run, (a_members_run_in_the_context [] w).2]
  | zero => simp
  | add Y Z _ _ hY hZ => simp only [map_add, hY, hZ]
  | smul r Y _ hY =>
      rw [map_smul, map_smul, hY, map_smul, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]

theorem inFirst_injective (hn : 1 ≤ n) : Function.Injective (inFirst (m := m) n) := fun X Y h => by
  ext i i'
  have := congrFun (congrFun h (ringAt (i, ⟨0, hn⟩))) (ringAt (i', ⟨0, hn⟩))
  simpa [inFirst_apply] using this

theorem inSecond_injective (hm : 1 ≤ m) : Function.Injective (inSecond (n := n) m) := fun X Y h => by
  ext i i'
  have := congrFun (congrFun h (ringAt (⟨0, hm⟩, i))) (ringAt (⟨0, hm⟩, i'))
  simpa [inSecond_apply] using this

/-- **7. The embeddings are of merged classes, not of listings.** A formal sum of one member's runs is readout-null for
that member exactly when, done on the context, it is readout-null there. -/
theorem the_embeddings_pass_to_the_merged_classes (eps : ℝ) (heps : 0 < eps) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (T₁ : Outs m → List (Hold m)) (h₁ : ∀ o, Tests (T₁ o) o) (T₂ : Outs n → List (Hold n)) (h₂ : ∀ o, Tests (T₂ o) o)
    (T : Outs (m * n) → List (Hold (m * n))) (hT : ∀ o, Tests (T o) o) :
    (∀ X : Formal m, X ∈ nullCont eps T₁ ↔ liftFirst n X ∈ nullCont eps T) ∧
      ∀ X : Formal n, X ∈ nullCont eps T₂ ↔ liftSecond m X ∈ nullCont eps T := by
  have k : ∀ X, X ∈ nullCont eps T ↔ mat (m * n) X = 0 := fun X =>
    (linear_score_separation eps heps T hT X).trans (nullScore_iff eps heps X)
  have k₁ : ∀ X, X ∈ nullCont eps T₁ ↔ mat m X = 0 := fun X =>
    (linear_score_separation eps heps T₁ h₁ X).trans (nullScore_iff eps heps X)
  have k₂ : ∀ X, X ∈ nullCont eps T₂ ↔ mat n X = 0 := fun X =>
    (linear_score_separation eps heps T₂ h₂ X).trans (nullScore_iff eps heps X)
  refine ⟨fun X => ?_, fun X => ?_⟩
  · rw [k₁, k, mat_liftFirst, map_eq_zero_iff _ (inFirst_injective hn)]
  · rw [k₂, k, mat_liftSecond, map_eq_zero_iff _ (inSecond_injective hm)]

/-- **8. Clause 25. The two images commute.** -/
theorem clause_25_they_commute (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    Commute (inFirst n X) (inSecond m Y) := by
  show _ * _ = _ * _
  rw [both_together, inFirst_apply, inSecond_apply, submatrix_mul_equiv, ← mul_kronecker_mul, one_mul, mul_one]

/-- **9. Clause 27. One quarter turn.** Each member's quarter turn is the context's quarter turn, and it is the run that
knocks all the context's rings once. -/
theorem clause_27_one_turn :
    inFirst n (Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)) = Complex.I • 1 ∧
      inSecond m (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = Complex.I • 1 := by
  constructor <;> rw [map_smul, map_one]

theorem runNum_lift (S : List (List (RMove m))) (S' : List (List (RMove n))) :
    runNum (S.map (firstRun n)) = inFirst n (runNum S) ∧ runNum (S'.map (secondRun m)) = inSecond m (runNum S') := by
  constructor
  · induction S with
    | nil => simp [runNum]
    | cons w S ih =>
        have c : ∀ {k : ℕ} (w : List (RMove k)) S, runNum (w :: S) = ract w + runNum S := fun _ _ => rfl
        rw [List.map_cons, c, c, ih, map_add, (a_members_run_in_the_context w []).1]
  · induction S' with
    | nil => simp [runNum]
    | cons w S ih =>
        have c : ∀ {k : ℕ} (w : List (RMove k)) S, runNum (w :: S) = ract w + runNum S := fun _ _ => rfl
        rw [List.map_cons, c, c, ih, map_add, (a_members_run_in_the_context [] w).2]

theorem runNum_oneThenOther (S : List (List (RMove m))) (S' : List (List (RMove n))) :
    runNum (oneThenOther S S') = inFirst n (runNum S) * inSecond m (runNum S') := by
  have c : ∀ {k : ℕ} (w : List (RMove k)) S, runNum (w :: S) = ract w + runNum S := fun _ _ => rfl
  have one : ∀ w : List (RMove m), runNum (S'.map fun w' => firstRun n w ++ secondRun m w') = inFirst n (ract w) * inSecond m (runNum S') := by
    intro w
    induction S' with
    | nil => simp [runNum]
    | cons w' S' ih =>
        rw [List.map_cons, c, c, ih, ract_app, (a_members_run_in_the_context w w').1, (a_members_run_in_the_context w w').2, map_add, mul_add]
  induction S with
  | nil => simp [oneThenOther, runNum]
  | cons w S ih =>
      rw [show oneThenOther (w :: S) S' = (S'.map fun w' => firstRun n w ++ secondRun m w') ++ oneThenOther S S' from rfl,
        runNum_append, one, ih, c, map_add, add_mul]

theorem runNum_flatMap {ι : Type*} (l : List ι) (f : ι → List (List (RMove n))) :
    runNum (l.flatMap f) = (l.map fun i => runNum (f i)).sum := by
  induction l with
  | nil => simp [runNum]
  | cons a l ih => rw [List.flatMap_cons, runNum_append, ih, List.map_cons, List.sum_cons]

/-- **10. Clause 28, by actual runs.** Every readout of the context with Gaussian whole entries, taken four times, is the
number of an actual family of runs, each of them a run of the first member and a run of the second. -/
theorem clause_28_by_actual_runs (Z : Matrix (Fin (m * n)) (Fin (m * n)) GaussianInt) :
    ∃ S : List (List (RMove (m * n))), (∀ s ∈ S, ∃ w w', s = firstRun n w ++ secondRun m w') ∧
      runNum S = (4 : ℤ) • Z.map GaussianInt.toComplex := by
  choose A hA using fun q : (Fin m × Fin n) × (Fin m × Fin n) =>
    every_doubled_map_is_a_familys (Matrix.single q.1.1 q.2.1 (Z (ringAt q.1) (ringAt q.2)))
  choose B hB using fun q : (Fin m × Fin n) × (Fin m × Fin n) =>
    every_doubled_map_is_a_familys (Matrix.single q.1.2 q.2.2 (1 : GaussianInt))
  have ent : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) GaussianInt) a b,
      ((2 : ℤ) • M.map GaussianInt.toComplex) a b = 2 * GaussianInt.toComplex (M a b) := fun M a b => by
    rw [Matrix.smul_apply, map_apply]; simp
  refine ⟨Finset.univ.toList.flatMap fun q => oneThenOther (A q) (B q), fun s hs => ?_, ?_⟩
  · obtain ⟨q, _, hs⟩ := List.mem_flatMap.1 hs
    obtain ⟨w, _, hs⟩ := List.mem_flatMap.1 hs
    obtain ⟨w', _, rfl⟩ := List.mem_map.1 hs
    exact ⟨w, w', rfl⟩
  · rw [runNum_flatMap, Finset.sum_map_toList]
    ext r s
    obtain ⟨p, rfl⟩ := ringAt.surjective r
    obtain ⟨p', rfl⟩ := ringAt.surjective s
    rw [Matrix.sum_apply, Finset.sum_eq_single (p, p')]
    · rw [runNum_oneThenOther, hA, hB, both_together]
      rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, kroneckerMap_apply, ent, ent, Matrix.smul_apply, map_apply]
      simp only [Matrix.single, of_apply, and_self, if_true, zsmul_eq_mul, map_one]
      push_cast; ring
    · rintro ⟨q, q'⟩ _ hq
      rw [runNum_oneThenOther, hA, hB, both_together]
      have : ¬(q = p ∧ q' = p') := fun h => hq (Prod.ext h.1 h.2)
      rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, kroneckerMap_apply, ent, ent]
      simp only [Matrix.single, of_apply]
      by_cases h1 : q.1 = p.1 ∧ q'.1 = p'.1
      · by_cases h2 : q.2 = p.2 ∧ q'.2 = p'.2
        · exact absurd ⟨Prod.ext h1.1 h2.1, Prod.ext h1.2 h2.2⟩ this
        · rw [if_neg h2, map_zero]; simp
      · rw [if_neg h1, map_zero]; simp
    · simp

/-- **11. Clause 28. The two images generate every readout of the context,** as a real algebra. -/
theorem clause_28_they_generate :
    Algebra.adjoin ℝ (Set.range (inFirst (m := m) n) ∪ Set.range (inSecond (n := n) m)) = ⊤ := by
  refine eq_top_iff.2 fun Z _ => ?_
  have e : Z = ∑ p : Fin m × Fin n, ∑ p' : Fin m × Fin n,
      inFirst n (Matrix.single p.1 p'.1 (Z (ringAt p) (ringAt p'))) * inSecond m (Matrix.single p.2 p'.2 1) := by
    ext r s
    obtain ⟨q, rfl⟩ := ringAt.surjective r
    obtain ⟨q', rfl⟩ := ringAt.surjective s
    rw [Matrix.sum_apply, Finset.sum_eq_single q, Matrix.sum_apply, Finset.sum_eq_single q']
    · rw [both_together]; simp [kroneckerMap_apply, Matrix.single]
    · intro p' _ h
      rw [both_together]
      simp only [submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply, Matrix.single, of_apply]
      by_cases h1 : p'.1 = q'.1
      · have : p'.2 ≠ q'.2 := fun h2 => h (Prod.ext h1 h2)
        simp [this]
      · simp [h1]
    · simp
    · intro p _ h
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun p' _ => ?_
      rw [both_together]
      simp only [submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply, Matrix.single, of_apply]
      by_cases h1 : p.1 = q.1
      · have : p.2 ≠ q.2 := fun h2 => h (Prod.ext h1 h2)
        simp [this]
      · simp [h1]
    · simp
  rw [e]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.sum_mem _ fun p' _ =>
    Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)) (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩))

/-- **12. The composite is the complex tensor product.** The product map of the two images is one to one and onto: so there
is an equivalence of algebras from the tensor product of the two members' readouts to the context's, taking each
product to the first's image times the second's. Tensor faithfulness, which Paper 5 leaves optional here, holds. -/
theorem the_composite_is_the_tensor_product :
    ∃ Φ : Matrix (Fin m) (Fin m) ℂ ⊗[ℂ] Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Matrix (Fin (m * n)) (Fin (m * n)) ℂ,
      ∀ X Y, Φ (X ⊗ₜ Y) = inFirst n X * inSecond m Y := by
  let f : Matrix (Fin m) (Fin m) ℂ ⊗[ℂ] Matrix (Fin n) (Fin n) ℂ →ₐ[ℂ] Matrix (Fin (m * n)) (Fin (m * n)) ℂ :=
    Algebra.TensorProduct.lift (inFirst n).toAlgHom (inSecond m).toAlgHom fun X Y => clause_25_they_commute X Y
  have hf : ∀ X Y, f (X ⊗ₜ Y) = inFirst n X * inSecond m Y := fun X Y => Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have onto : Function.Surjective f := by
    have t : Algebra.adjoin ℝ (Set.range (inFirst (m := m) n) ∪ Set.range (inSecond (n := n) m)) ≤
        (f.range).restrictScalars ℝ := by
      refine Algebra.adjoin_le ?_
      rintro _ (⟨X, rfl⟩ | ⟨Y, rfl⟩)
      · exact ⟨X ⊗ₜ 1, by show f _ = _; rw [hf, map_one, mul_one]⟩
      · exact ⟨1 ⊗ₜ Y, by show f _ = _; rw [hf, map_one, one_mul]⟩
    intro Z
    exact t (clause_28_they_generate ▸ Algebra.mem_top)
  have dim : Module.finrank ℂ (Matrix (Fin m) (Fin m) ℂ ⊗[ℂ] Matrix (Fin n) (Fin n) ℂ) =
      Module.finrank ℂ (Matrix (Fin (m * n)) (Fin (m * n)) ℂ) := by
    simp [Module.finrank_tensorProduct, Module.finrank_matrix]; ring
  have one : Function.Injective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) dim).2 onto
  exact ⟨AlgEquiv.ofBijective f ⟨one, onto⟩, hf⟩

theorem pairs_num (F : List (Outs m)) (G : List (Outs n)) (i : Fin m) (j : Fin n) :
    famNum (pairs F G) (ringAt (i, j)) = famNum F i * famNum G j := by
  have one : ∀ a : Outs m, famNum (G.map (across a)) (ringAt (i, j)) = phases a i * famNum G j := by
    intro a
    induction G with
    | nil => simp [famNum]
    | cons b G ih =>
        rw [List.map_cons, famNum_cons, famNum_cons, Pi.add_apply, Pi.add_apply, ih, a_pair_reads_the_product]; ring
  induction F with
  | nil => simp [pairs, famNum]
  | cons a F ih =>
      have : pairs (a :: F) G = G.map (across a) ++ pairs F G := by simp [pairs]
      rw [this, famNum_append, Pi.add_apply, one, ih, famNum_cons, Pi.add_apply]; ring

theorem famNum_flatMap {ι : Type*} (l : List ι) (f : ι → List (Outs n)) :
    famNum (l.flatMap f) = (l.map fun i => famNum (f i)).sum := by
  induction l with
  | nil => simp [famNum]
  | cons a l ih => rw [List.flatMap_cons, famNum_append, ih, List.map_cons, List.sum_cons]

/-- **13. Pairs, sums of pairs, and nothing more.** A family of pairs is a family of readings of the context. And whatever
family of readings the context has, drawn twice it reads, output by output, as a family of pairs. -/
theorem whatever_it_holds_is_a_sum_of_pairs (Q : List (Outs (m * n))) :
    ∃ L : List (Outs m × Outs n), ∀ i, oriented (Q ++ Q) i = oriented (L.map fun p => across p.1 p.2) i := by
  let row : Outs (m * n) → Fin n → Outs m := fun q j p => q (ringAt (p.1, j), p.2)
  let up : Outs n := fun _ => false
  let dn : Fin n → Outs n := fun j p => decide (p.1 ≠ j)
  let L : List (Outs m × Outs n) := Q.flatMap fun q => (List.finRange n).flatMap fun j => [(row q j, up), (row q j, dn j)]
  have hrow : ∀ q j i, phases (row q j) i = phases q (ringAt (i, j)) := fun _ _ _ => rfl
  have hdn : ∀ j j', phases (dn j) j' = if j' = j then 1 else -1 := fun j j' => by
    by_cases h : j' = j <;> simp [phases, dn, ph, h]
  have hup : ∀ j', phases up j' = 1 := fun j' => by simp [phases, up, ph]
  have each : ∀ q, famNum (((List.finRange n).flatMap fun j => [(row q j, up), (row q j, dn j)]).map fun p => across p.1 p.2) =
      phases q + phases q := by
    intro q
    rw [List.map_flatMap, famNum_flatMap]
    funext r
    obtain ⟨⟨i, j⟩, rfl⟩ := ringAt.surjective r
    rw [← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_apply, Finset.sum_eq_single j]
    · simp only [List.map_cons, List.map_nil, famNum, List.sum_cons, List.sum_nil, add_zero, Pi.add_apply, a_pair_reads_the_product,
        hrow, hdn, hup, if_true, mul_one]
    · intro j' _ h
      simp only [List.map_cons, List.map_nil, famNum, List.sum_cons, List.sum_nil, add_zero, Pi.add_apply, a_pair_reads_the_product,
        hrow, hdn, hup, if_neg (Ne.symm h)]
      ring
    · simp
  refine ⟨L, (same_counts_iff_same_number _ _).2 ?_⟩
  show _ = famNum ((Q.flatMap _).map _)
  rw [List.map_flatMap, famNum_flatMap, famNum_append]
  simp only [each]
  induction Q with
  | nil => simp [famNum]
  | cons q Q ih => rw [famNum_cons, List.map_cons, List.sum_cons, ← ih]; abel

end APFSib.K4OnTheOccupant

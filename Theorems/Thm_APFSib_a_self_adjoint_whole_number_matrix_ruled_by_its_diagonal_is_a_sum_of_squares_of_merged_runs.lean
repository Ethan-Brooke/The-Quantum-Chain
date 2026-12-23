/-
name: APFSib_a_self_adjoint_whole_number_matrix_ruled_by_its_diagonal_is_a_sum_of_squares_of_merged_runs
title: A self-adjoint whole-number matrix ruled by its diagonal is a sum of squares of merged runs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem on the rebuilt occupant, Closet d8a13b846, 22 December 2026, on the author's word to him of 15:37, "It's discharged what's next";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. squared_of_whole, squared_of_a_pair, squared_of_one, squared_of_an_entry: the pieces, each four times over the summed squares of an event's branches.
 2. ruled_by_its_diagonal: if every diagonal entry is at least the others of its row, counted in whole numbers, twice the matrix is such a sum.
note: This is what makes up the small remainder that rounding leaves in the next theorem of the packet. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_TheSummedSquaresOfAnEventsBranchesAndWhatIsSuchASum
import Theorems.Thm_APFSib_K5_on_the_rebuilt_occupant_its_four_clauses_together_for_every_event_of_the_fragment_on_a_member_beside_a_reference_of_the_occupants_own_rings
import Definitions.Def_APFSib_OneEventAfterAnother

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

theorem squares_append (X Y : Event n) : squares (X ++ Y) = squares X + squares Y := by simp [squares]

theorem Squared.zero : Squared (0 : Matrix (Fin n) (Fin n) ℂ) := ⟨[], by simp [squares]⟩

theorem Squared.add {A B : Matrix (Fin n) (Fin n) ℂ} : Squared A → Squared B → Squared (A + B) := by
  rintro ⟨X, hX⟩ ⟨Y, hY⟩; exact ⟨X ++ Y, by rw [squares_append, hX, hY, smul_add]⟩

theorem Squared.times {A : Matrix (Fin n) (Fin n) ℂ} (h : Squared A) (m : ℕ) : Squared (((m : ℕ) : ℂ) • A) := by
  induction m with
  | zero => simpa using Squared.zero
  | succ m ih => rw [Nat.cast_succ, add_smul, one_smul]; exact ih.add h

theorem Squared.sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℂ) (h : ∀ i ∈ s, Squared (f i)) : Squared (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Squared.zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The square of any matrix of Gaussian whole numbers. -/
theorem squared_of_whole (G : Matrix (Fin n) (Fin n) GaussianInt) :
    Squared ((G.map GaussianInt.toComplex)ᴴ * G.map GaussianInt.toComplex) := by
  obtain ⟨S, hS⟩ := every_doubled_map_is_a_familys G
  refine ⟨[S], ?_⟩
  have : runNum S = (2 : ℂ) • G.map GaussianInt.toComplex := by rw [hS, two_smul ℤ, two_smul ℂ]
  simp only [squares, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [this, conjTranspose_smul, smul_mul_smul_comm]
  congr 1; simp; norm_num

/-- One row, with a one at `i` and the number `u` at `j`. -/
theorem squared_of_a_pair (i j : Fin n) (u : GaussianInt) (hu : star u.toComplex * u.toComplex = 1) :
    Squared (single i i (1 : ℂ) + single j j 1 + single i j u.toComplex + single j i (star u.toComplex)) := by
  have h := squared_of_whole (single i i (1 : GaussianInt) + single i j u)
  convert h using 1
  have m : (single i i (1 : GaussianInt) + single i j u).map GaussianInt.toComplex = single i i (1 : ℂ) + single i j u.toComplex := by
    ext a b; simp only [Matrix.map_apply, Matrix.add_apply, single_apply, map_add]
    congr 1 <;> split_ifs <;> simp
  rw [m, conjTranspose_add, conjTranspose_single, conjTranspose_single, add_mul, mul_add, mul_add]
  simp only [single_mul_single_same, star_one, mul_one, one_mul, hu]
  abel

theorem squared_of_one (i : Fin n) : Squared (single i i (1 : ℂ)) := by
  have h := squared_of_whole (single i i (1 : GaussianInt))
  convert h using 1
  have m : (single i i (1 : GaussianInt)).map GaussianInt.toComplex = single i i (1 : ℂ) := by
    ext a b; simp only [Matrix.map_apply, single_apply]; split_ifs <;> simp
  rw [m, conjTranspose_single, single_mul_single_same]; simp

/-- A pair of mirror entries with the diagonal they need. -/
theorem squared_of_an_entry (i j : Fin n) (z : GaussianInt) :
    Squared (((heft z : ℕ) : ℂ) • (single i i (1 : ℂ) + single j j 1) + single i j z.toComplex + single j i (star z.toComplex)) := by
  have part : ∀ (m : ℤ) (u : GaussianInt), star u.toComplex * u.toComplex = 1 →
      Squared (((m.natAbs : ℕ) : ℂ) • (single i i (1 : ℂ) + single j j 1) + single i j ((m : ℂ) * u.toComplex) +
        single j i (star ((m : ℂ) * u.toComplex))) := by
    intro m u hu
    have key : ∀ w : GaussianInt, star w.toComplex * w.toComplex = 1 → ((m.natAbs : ℕ) : ℂ) * w.toComplex = (m : ℂ) * u.toComplex →
        Squared (((m.natAbs : ℕ) : ℂ) • (single i i (1 : ℂ) + single j j 1) + single i j ((m : ℂ) * u.toComplex) +
          single j i (star ((m : ℂ) * u.toComplex))) := by
      intro w hw e
      have h := (squared_of_a_pair i j w hw).times m.natAbs
      convert h using 1
      rw [← e, smul_add, smul_add, smul_single, smul_single]
      simp [star_mul', smul_eq_mul]
    rcases Int.natAbs_eq m with h | h
    · refine key u hu ?_
      congr 1; conv_rhs => rw [h]
      simp
    · refine key (-u) (by simpa using hu) ?_
      conv_rhs => rw [h]
      simp
  have a := part z.re 1 (by simp)
  have b := part z.im ⟨0, 1⟩ (by simp [GaussianInt.toComplex_def])
  convert a.add b using 1
  have e : z.toComplex = (z.re : ℂ) * GaussianInt.toComplex 1 + (z.im : ℂ) * GaussianInt.toComplex ⟨0, 1⟩ := by
    simp [GaussianInt.toComplex_def]
  rw [e, star_add, single_add, single_add, heft, Nat.cast_add, add_smul]
  abel

/-- **1. A self-adjoint matrix of Gaussian whole numbers ruled by its diagonal is a sum of squares of families.** -/
theorem ruled_by_its_diagonal (h : Matrix (Fin n) (Fin n) GaussianInt) (sa : hᴴ = h)
    (dom : ∀ i, ((∑ j ∈ Finset.univ.erase i, heft (h i j) : ℕ) : ℤ) ≤ (h i i).re) : Squared ((2 : ℂ) • h.map GaussianInt.toComplex) := by
  classical
  have im0 : ∀ i, (h i i).im = 0 := fun i => by
    have := congrArg Zsqrtd.im (congrFun (congrFun sa i) i)
    rw [conjTranspose_apply, Zsqrtd.im_star] at this; omega
  have mir : ∀ i j, star (h i j).toComplex = (h j i).toComplex := fun i j => by
    rw [← congrFun (congrFun sa j) i, conjTranspose_apply]; exact (GaussianInt.toComplex_star _).symm
  have hs : ∀ i j, heft (h i j) = heft (h j i) := fun i j => by
    rw [← congrFun (congrFun sa j) i, conjTranspose_apply]; simp [heft]
  let D : Fin n → ℕ := fun i => ((h i i).re - (∑ j ∈ Finset.univ.erase i, heft (h i j) : ℕ)).toNat
  have hD : ∀ i, (D i : ℂ) = (h i i).toComplex - ((∑ j ∈ Finset.univ.erase i, heft (h i j) : ℕ) : ℂ) := fun i => by
    have a : ((D i : ℕ) : ℤ) = (h i i).re - (∑ j ∈ Finset.univ.erase i, heft (h i j) : ℕ) := Int.toNat_of_nonneg (sub_nonneg.2 (dom i))
    have b : (h i i).toComplex = ((h i i).re : ℂ) := by rw [GaussianInt.toComplex_def, im0]; simp
    rw [b, ← Int.cast_natCast (R := ℂ), a]; push_cast; ring
  let t : Fin n → Fin n → Matrix (Fin n) (Fin n) ℂ := fun i j =>
    ((heft (h i j) : ℕ) : ℂ) • (single i i (1 : ℂ) + single j j 1) + single i j (h i j).toComplex + single j i (star (h i j).toComplex)
  have all : (2 : ℂ) • h.map GaussianInt.toComplex =
      (∑ i, ∑ j ∈ Finset.univ.erase i, t i j) + ∑ i, ((D i : ℕ) : ℂ) • (((2 : ℕ) : ℂ) • single i i (1 : ℂ)) := by
    have er : ∀ (i : Fin n) (f : Fin n → ℂ), ∑ j ∈ Finset.univ.erase i, f j = ∑ j, if j = i then 0 else f j := fun i f => by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j = i) (fun j => if j = i then 0 else f j)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter fun j => j = i) fun j hj => by rw [if_pos (Finset.mem_filter.1 hj).2], zero_add]
      refine Finset.sum_congr (by ext j; simp) fun j hj => ?_
      rw [if_neg (Finset.mem_filter.1 hj).2]
    ext a b
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, single_apply, t]
    simp only [er]
    by_cases e : a = b
    · subst e
      have c1 : ∀ i j : Fin n, (if j = i then (0 : ℂ) else (heft (h i j) : ℂ) * ((if i = a ∧ i = a then 1 else 0) + if j = a ∧ j = a then 1 else 0) +
          (if i = a ∧ j = a then (h i j).toComplex else 0) + if j = a ∧ i = a then star (h i j).toComplex else 0) =
          (if i = a then (if j = a then 0 else (heft (h a j) : ℂ)) else 0) + if j = a then (if i = a then 0 else (heft (h a i) : ℂ)) else 0 := by
        intro i j
        by_cases hi : i = a <;> by_cases hj : j = a
        · subst hi; subst hj; simp
        · subst hi; simp [hj]
        · subst hj; simp [hi, Ne.symm hi, hs i j]
        · simp [hi, hj]
      simp only [c1, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => if j = a then (if i = a then (0 : ℂ) else (heft (h a i) : ℂ)) else 0)]
      simp only [and_self, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hD]; push_cast; rw [er]; ring
    · have c1 : ∀ i j : Fin n, (if j = i then (0 : ℂ) else (heft (h i j) : ℂ) * ((if i = a ∧ i = b then 1 else 0) + if j = a ∧ j = b then 1 else 0) +
          (if i = a ∧ j = b then (h i j).toComplex else 0) + if j = a ∧ i = b then star (h i j).toComplex else 0) =
          (if i = a then (if j = b then (h a b).toComplex else 0) else 0) + if i = b then (if j = a then (h a b).toComplex else 0) else 0 := by
        intro i j
        have n1 : ¬(i = a ∧ i = b) := fun h => e (h.1.symm.trans h.2)
        have n2 : ¬(j = a ∧ j = b) := fun h => e (h.1.symm.trans h.2)
        rw [if_neg n1, if_neg n2]
        by_cases hi : i = a
        · subst hi
          by_cases hj : j = b
          · subst hj; simp [Ne.symm e, e]
          · by_cases hj' : j = i <;> simp [hj, hj', e]
        · by_cases hi' : i = b
          · subst hi'
            by_cases hj : j = a
            · subst hj; simp [e, hi, mir]
            · simp [hi, hj]
          · simp [hi, hi']
      have c2 : ∀ i : Fin n, ¬(i = a ∧ i = b) := fun i h => e (h.1.symm.trans h.2)
      simp only [c1, Finset.sum_add_distrib]
      simp only [c2, if_false, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
  rw [all]
  refine (Squared.sum _ _ fun i _ => Squared.sum _ _ fun j _ => ?_).add (Squared.sum _ _ fun i _ => ((squared_of_one i).times 2).times _)
  exact squared_of_an_entry i j _

end APFSib.ClosingOnTheOccupant

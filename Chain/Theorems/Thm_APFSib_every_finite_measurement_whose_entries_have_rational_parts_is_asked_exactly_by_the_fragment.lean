/-
name: APFSib_every_finite_measurement_whose_entries_have_rational_parts_is_asked_exactly_by_the_fragment
title: Every finite measurement whose entries have rational parts is asked exactly by the fragment
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem whole on the rebuilt occupant, Closet eeb3f3892, 22 December 2026, on the author's word to him of 16:05, "Let's build closing theorem";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For a member of n held rings.
 1. every_rational_positive_matrix_is_reached: a positive matrix with rational entries is, up to one whole-number scale squared, the summed squares of an event's branches.
 2. effects_are_rational: every event's effect has rational entries.
 3. every_rational_measurement_is_asked: positive matrices with rational entries that sum to the unit are the effects of questions asked together, exactly.
note: A rational entry here is a complex number whose two parts are rational. No bound is given on how many runs a measurement takes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_MatricesWithRationalEntriesAndThoseThatAreAnEventsSummedSquaresUpToAScale
import Theorems.Thm_APFSib_every_density_every_finite_measurement_and_every_channel_is_approached_by_the_fragments_states_questions_and_changes_so_the_far_end_as_ruled_holds

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

theorem star_rat {z : ℂ} (h : z ∈ ratParts) : star z ∈ ratParts := by
  obtain ⟨p, q, h1, h2⟩ := h
  exact ⟨p, -q, by simpa using h1, by simp [h2]⟩

theorem real_rat (q : ℚ) : ((q : ℝ) : ℂ) ∈ ratParts := ⟨q, 0, by simp, by simp⟩

theorem nat_rat (m : ℕ) : (m : ℂ) ∈ ratParts := ⟨m, 0, by simp, by simp⟩

theorem whole_rat (z : GaussianInt) : z.toComplex ∈ ratParts := ⟨z.re, z.im, by
  rw [GaussianInt.toComplex_def]; simp, by rw [GaussianInt.toComplex_def]; simp⟩

theorem Rational.mul {A B : Matrix (Fin n) (Fin n) ℂ} (hA : Rational A) (hB : Rational B) : Rational (A * B) := fun i j => by
  rw [mul_apply]; exact Subring.sum_mem _ fun k _ => ratParts.mul_mem (hA i k) (hB k j)

theorem Rational.add {A B : Matrix (Fin n) (Fin n) ℂ} (hA : Rational A) (hB : Rational B) : Rational (A + B) := fun i j => ratParts.add_mem (hA i j) (hB i j)

theorem Rational.sub {A B : Matrix (Fin n) (Fin n) ℂ} (hA : Rational A) (hB : Rational B) : Rational (A - B) := fun i j => ratParts.sub_mem (hA i j) (hB i j)

theorem Rational.adj {A : Matrix (Fin n) (Fin n) ℂ} (hA : Rational A) : Rational Aᴴ := fun i j => star_rat (hA j i)

theorem Rational.times {A : Matrix (Fin n) (Fin n) ℂ} (hA : Rational A) {c : ℂ} (hc : c ∈ ratParts) : Rational (c • A) := fun i j => ratParts.mul_mem hc (hA i j)

theorem Rational.one : Rational (1 : Matrix (Fin n) (Fin n) ℂ) := fun i j => by
  rw [one_apply]; split_ifs
  · exact ratParts.one_mem
  · exact ratParts.zero_mem

/-- A common scale on which finitely many rational numbers are Gaussian whole numbers. -/
theorem a_common_scale {ι : Type*} [Fintype ι] (w : ι → ℂ) (h : ∀ i, w i ∈ ratParts) :
    ∃ D : ℕ, 1 ≤ D ∧ ∃ g : ι → GaussianInt, ∀ i, (g i).toComplex = (D : ℂ) * w i := by
  classical
  choose p q hp hq using h
  let d : ι → ℕ := fun i => (p i).den * (q i).den
  have dpos : ∀ i, 0 < d i := fun i => Nat.mul_pos (p i).pos (q i).pos
  refine ⟨∏ i, d i, Finset.prod_pos fun i _ => dpos i, ?_⟩
  have one : ∀ i, ∃ g : GaussianInt, g.toComplex = ((∏ i, d i : ℕ) : ℂ) * w i := fun i => by
    let c : ℕ := ∏ j ∈ Finset.univ.erase i, d j
    refine ⟨⟨c * (q i).den * (p i).num, c * (p i).den * (q i).num⟩, ?_⟩
    have e : (∏ i, d i) = d i * c := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have a : ((p i : ℝ)) * (p i).den = (p i).num := by exact_mod_cast Rat.mul_den_eq_num (p i)
    have b : ((q i : ℝ)) * (q i).den = (q i).num := by exact_mod_cast Rat.mul_den_eq_num (q i)
    rw [e]
    apply Complex.ext
    · rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, hp]
      rw [GaussianInt.toComplex_def]; simp only [d]; push_cast
      simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
      rw [← a]; ring
    · rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul, hq]
      rw [GaussianInt.toComplex_def]; simp only [d]; push_cast
      simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
      rw [← b]; ring
  choose g hg using one
  exact ⟨g, hg⟩

/-- **14. Taken apart ring by ring.** Whatever holds of nought, of sums, of nonnegative rational multiples and of the squares
of rational vectors holds of every rational positive matrix. -/
theorem taken_apart (R : Matrix (Fin n) (Fin n) ℂ → Prop) (z : R 0) (a : ∀ A B, R A → R B → R (A + B))
    (s : ∀ (q : ℚ) A, 0 ≤ q → R A → R (((q : ℝ) : ℂ) • A)) (v : ∀ w : Fin n → ℂ, (∀ i, w i ∈ ratParts) → R (vecMulVec w (star w)))
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.PosSemidef) (hr : Rational M) : R M := by
  classical
  suffices key : ∀ (t : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℂ), M.PosSemidef → Rational M → (∀ i j, i ∉ t → M i j = 0) → R M from
    key Finset.univ M hM hr fun i _ h => absurd (Finset.mem_univ i) h
  intro t
  induction t using Finset.induction_on with
  | empty =>
      intro M _ _ h
      rw [show M = 0 from by ext i j; exact h i j (Finset.notMem_empty _)]; exact z
  | insert k t _ ih =>
      intro M hM hr h
      have mir : ∀ i j, star (M i j) = M j i := fun i j => by rw [← conjTranspose_apply, hM.1]
      obtain ⟨d, e, hd, he⟩ := hr k k
      have e0 : (M k k).im = 0 := by have := congrArg Complex.im (mir k k); rw [Complex.star_def, Complex.conj_im] at this; linarith
      have Mkk : M k k = ((d : ℝ) : ℂ) := Complex.ext (by rw [hd]; simp) (by rw [e0]; simp)
      by_cases d0 : d = 0
      · -- a ring with nought on the diagonal has nought in its whole row
        have row : ∀ j, M k j = 0 := by
          obtain ⟨C, hC⟩ := a_positive_matrix_is_a_square hM
          have : ∑ x, Complex.normSq (C x k) = 0 := by
            have := congrArg Complex.re (congrFun (congrFun hC k) k)
            rw [Mkk, d0, mul_apply, Complex.re_sum] at this
            simp only [conjTranspose_apply, Rat.cast_zero, Complex.ofReal_zero, Complex.zero_re] at this
            rw [this]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
          have c0 : ∀ x, C x k = 0 := fun x => Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).1 this x (Finset.mem_univ x))
          intro j; rw [hC, mul_apply]
          exact Finset.sum_eq_zero fun x _ => by rw [conjTranspose_apply, c0, star_zero, zero_mul]
        refine ih M hM hr fun i j hi => ?_
        by_cases ik : i = k
        · rw [ik]; exact row j
        · exact h i j fun c => (Finset.mem_insert.1 c).elim ik hi
      · -- otherwise its row's square comes off, and leaves a positive matrix with that row gone
        have dpos : 0 < d := by
          have : (0 : ℝ) ≤ (M k k).re := by
            have := (Complex.le_def.1 (hM.diag_nonneg (i := k))).1; simpa using this
          rw [hd] at this
          exact lt_of_le_of_ne (by exact_mod_cast this) (Ne.symm d0)
        have dc : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast d0
        let w : Fin n → ℂ := fun i => M i k
        let M' : Matrix (Fin n) (Fin n) ℂ := M - (((d⁻¹ : ℚ) : ℝ) : ℂ) • vecMulVec w (star w)
        have ent : ∀ i j, M' i j = M i j - ((d : ℝ) : ℂ)⁻¹ * (M i k * M k j) := fun i j => by
          simp only [M', w, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, mir, smul_eq_mul]; push_cast; rfl
        let C : Matrix (Fin n) (Fin n) ℂ := 1 - ((d : ℝ) : ℂ)⁻¹ • vecMulVec (Pi.single k 1) (fun j => M k j)
        have CMC : Cᴴ * M * C = M' := by
          have r1 : M * vecMulVec (Pi.single k 1) (fun j => M k j) = vecMulVec w fun j => M k j := by
            rw [mul_vecMulVec]; congr 1; ext i; simp [mulVec_single, w]
          have r2 : (vecMulVec (Pi.single k (1 : ℂ)) (fun j => M k j))ᴴ * M = vecMulVec w fun j => M k j := by
            ext i j; rw [mul_apply, Finset.sum_eq_single k (fun x _ hx => by simp [vecMulVec_apply, hx]) (by simp)]
            simp [vecMulVec_apply, w, ← mir i k]
          have r3 : (vecMulVec w fun j => M k j) * vecMulVec (Pi.single k (1 : ℂ)) (fun j => M k j) = ((d : ℝ) : ℂ) • vecMulVec w fun j => M k j := by
            ext i j; rw [mul_apply, Finset.sum_eq_single k (fun x _ hx => by simp [vecMulVec_apply, hx]) (by simp)]
            simp only [vecMulVec_apply, w, Mkk, Pi.single_eq_same, one_mul, Matrix.smul_apply, smul_eq_mul]; ring
          have cs : star (((d : ℝ) : ℂ)⁻¹) = ((d : ℝ) : ℂ)⁻¹ := by rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
          have fin : M' = M - ((d : ℝ) : ℂ)⁻¹ • vecMulVec w fun j => M k j := by
            ext i j; rw [ent, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
          rw [fin]
          simp only [C]
          rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, cs, sub_mul, one_mul, smul_mul_assoc, r2, mul_sub, mul_one, sub_mul, mul_smul_comm, r1,
            mul_smul_comm, smul_mul_assoc, r3, smul_smul ((d : ℝ) : ℂ)⁻¹ ((d : ℝ) : ℂ), inv_mul_cancel₀ dc, one_smul]
          abel
        have M'pos : M'.PosSemidef := CMC ▸ hM.conjTranspose_mul_mul_same C
        have M'rat : Rational M' := hr.sub (Rational.times (fun i j => by rw [vecMulVec_apply]; exact ratParts.mul_mem (hr i k) (star_rat (hr j k))) (real_rat _))
        have M'supp : ∀ i j, i ∉ t → M' i j = 0 := fun i j hi => by
          by_cases ik : i = k
          · rw [ent, ik, Mkk, ← mul_assoc, inv_mul_cancel₀ dc, one_mul, sub_self]
          · have o := fun j => h i j fun c => (Finset.mem_insert.1 c).elim ik hi
            rw [ent, o, o]; simp
        rw [show M = M' + (((d⁻¹ : ℚ) : ℝ) : ℂ) • vecMulVec w (star w) by simp [M']]
        exact a _ _ (ih M' M'pos M'rat M'supp) (s _ _ (inv_nonneg.2 dpos.le) (v w fun i => hr i k))

/-- A branch's runs, each repeated `m` times. -/
theorem repeated_num (S : Branch n) (m : ℕ) : ∃ S' : Branch n, runNum S' = (m : ℂ) • runNum S := by
  refine ⟨(List.replicate m S).flatten, ?_⟩
  induction m with
  | zero => simp [runNum]
  | succ m ih => rw [List.replicate_succ, List.flatten_cons, runNum_append, ih, Nat.cast_succ, add_smul, one_smul, add_comm]

theorem squares_scaled (X : Event n) (m : ℕ) : ∃ Y : Event n, squares Y = ((m : ℂ) ^ 2) • squares X := by
  induction X with
  | nil => exact ⟨[], by simp [squares]⟩
  | cons S X ih =>
      obtain ⟨Y, hY⟩ := ih
      obtain ⟨S', hS'⟩ := repeated_num S m
      refine ⟨S' :: Y, ?_⟩
      have c : ∀ (S : Branch n) X, squares (S :: X) = (runNum S)ᴴ * runNum S + squares X := fun S X => by simp [squares]
      rw [c, c, hY, hS', conjTranspose_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_natCast, smul_add, sq]

theorem Reached.finer {A : Matrix (Fin n) (Fin n) ℂ} {c : ℕ} {X : Event n} (h : squares X = ((c : ℂ) ^ 2) • A) (m : ℕ) :
    ∃ Y : Event n, squares Y = (((c * m : ℕ) : ℂ) ^ 2) • A := by
  obtain ⟨Y, hY⟩ := squares_scaled X m
  exact ⟨Y, by rw [hY, h, smul_smul]; congr 1; push_cast; ring⟩

/-- **15. Every rational positive matrix is reached exactly.** -/
theorem every_rational_positive_matrix_is_reached (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.PosSemidef) (hr : Rational M) : Reached M := by
  refine taken_apart Reached ⟨1, le_rfl, [], by simp [squares]⟩ ?_ ?_ ?_ M hM hr
  · rintro A B ⟨c, hc, X, hX⟩ ⟨c', hc', Y, hY⟩
    obtain ⟨X', hX'⟩ := Reached.finer hX c'
    obtain ⟨Y', hY'⟩ := Reached.finer hY c
    exact ⟨c * c', Nat.mul_pos hc hc', X' ++ Y', by rw [squares_append, hX', hY', smul_add, mul_comm c' c]⟩
  · rintro q A hq ⟨c, hc, X, hX⟩
    -- `q` is `a / b`, that is `a * b` copies over `b * b`
    let a := q.num.toNat
    have qa : (q : ℝ) = a / q.den := by
      have : ((a : ℤ) : ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)
      rw [Int.cast_natCast] at this
      rw [this]; exact_mod_cast (Rat.num_div_den q).symm
    have copies : ∀ m : ℕ, squares ((List.replicate m X).flatten) = (m : ℂ) • squares X := fun m => by
      induction m with
      | zero => simp [squares]
      | succ m ih => rw [List.replicate_succ, List.flatten_cons, squares_append, ih, Nat.cast_succ, add_smul, one_smul, add_comm]
    refine ⟨c * q.den, Nat.mul_pos hc q.pos, (List.replicate (a * q.den) X).flatten, ?_⟩
    have b0 : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_nz
    rw [copies, hX, smul_smul, smul_smul, qa]
    congr 1; push_cast; field_simp
  · intro w hw
    by_cases n0 : n = 0
    · subst n0; exact ⟨1, le_rfl, [], by ext i; exact i.elim0⟩
    obtain ⟨D, hD, g, hg⟩ := a_common_scale w hw
    let k : Fin n := ⟨0, Nat.pos_of_ne_zero n0⟩
    -- one row, the numbers turned over
    let G : Matrix (Fin n) (Fin n) GaussianInt := of fun i j => if i = k then star (g j) else 0
    obtain ⟨X, hX⟩ := squared_of_whole G
    refine ⟨2 * D, by omega, X, ?_⟩
    rw [hX, ← sub_eq_zero]
    have : (G.map GaussianInt.toComplex)ᴴ * G.map GaussianInt.toComplex = ((D : ℂ) ^ 2) • vecMulVec w (star w) := by
      ext i j
      rw [mul_apply, Finset.sum_eq_single k (fun x _ hx => by simp [G, hx]) (by simp)]
      have gs : ∀ j, (G.map GaussianInt.toComplex) k j = star ((D : ℂ) * w j) := fun j => by
        rw [Matrix.map_apply, ← hg]; simp only [G, of_apply, if_true]; exact GaussianInt.toComplex_star _
      rw [conjTranspose_apply, gs, gs, star_star, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, star_mul', smul_eq_mul]
      rw [Complex.star_def, map_natCast]; ring
    rw [this, smul_smul, ← sub_smul]
    push_cast; rw [show (4 : ℂ) * (D : ℂ) ^ 2 - (2 * D) ^ 2 = 0 by ring, zero_smul]

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- Every question's effect is rational. -/
theorem effects_are_rational (N L : ℕ) (E : Event n) : Rational (backOf N L E) := by
  have r : ∀ S : Branch n, Rational (runNum S) := fun S => by
    induction S with
    | nil => intro i j; simp [runNum]
    | cons w S ih =>
        rw [show runNum (w :: S) = ract w + runNum S from rfl]
        refine Rational.add (fun i j => ?_) ih
        rw [← ractZ_map]; exact whole_rat _
  have q : Rational (E.map fun S => (runNum S)ᴴ * runNum S).sum := by
    induction E with
    | nil => intro i j; simp
    | cons S E ih => rw [List.map_cons, List.sum_cons]; exact ((r S).adj.mul (r S)).add ih
  rw [backOf]
  refine q.times ?_
  have := real_rat (1 / (N * L ^ 2))
  push_cast at this ⊢; exact this

include heps hT in
/-- **16. Every rational finite measurement is asked exactly.** -/
theorem every_rational_measurement_is_asked (k : ℕ) (Es : Fin k → Matrix (Fin n) (Fin n) ℂ) (hp : ∀ o, (Es o).PosSemidef) (hr : ∀ o, Rational (Es o))
    (h1 : ∑ o, Es o = 1) : ∃ (L : ℕ) (E : Fin k → Event n) (hL : 1 ≤ L) (all : ∀ F : Kept n, ∑ o, share eps T 1 L (E o) F.1 = 1),
      ∀ o, backOf (⟨k, 1, L, E, le_rfl, hL, all⟩ : Asked eps T).N L (E o) = Es o := by
  classical
  choose c hc X hX using fun o => every_rational_positive_matrix_is_reached (Es o) (hp o) (hr o)
  let L : ℕ := ∏ o, c o
  have hL : 1 ≤ L := by
    have : 0 < ∏ o, c o := Finset.prod_pos fun o _ => hc o
    exact this
  have fine : ∀ o, ∃ Y : Event n, squares Y = ((L : ℂ) ^ 2) • Es o := fun o => by
    obtain ⟨Y, hY⟩ := Reached.finer (hX o) (∏ j ∈ Finset.univ.erase o, c j)
    exact ⟨Y, by rw [hY, Finset.mul_prod_erase _ _ (Finset.mem_univ o)]⟩
  choose E hE using fine
  have L0 : ((L : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne')
  have bE : ∀ o, backOf 1 L (E o) = Es o := fun o => by rw [backOf_squares, hE, smul_smul, inv_mul_cancel₀ L0, one_smul]
  refine ⟨L, E, hL, fun F => ?_, bE⟩
  simp only [fun o => (the_share_is_a_trace eps heps T hT 1 L le_rfl hL (E o) F).1, bE]
  rw [← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, h1, mul_one, rho_trace F, Complex.one_re]

end APFSib.ClosingOnTheOccupant

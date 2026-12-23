/-
name: APFSib_K2_on_the_rebuilt_occupant_the_certain_effect_what_is_returned_the_order_from_families_of_preparations_and_each_states_one_density
title: K2 on the rebuilt occupant: the certain effect, what is returned, the order from families of preparations, and each state's one density
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet f32bce58c, 22 December 2026, on the author's words to her: 09:20 "Let's move on to k2 - what is required to discharge k2" and 09:24
 "Yes, we should be able to prove that, proceed and try to close all of it"; research, not reviewed by the Auditor, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Each effect lies between nought and the unit. What is returned is the state's reading of the effect; for one preparation and one run it is a
    share of the whole bill of a completed run.
 2. Doing nothing returns one on every preparation. Its class is the unit, the only such self-adjoint class. As a process it is not the
    identity channel.
 3. Real combinations of these effects give every self-adjoint class.
 4. Families of preparations determine the order, and measurements are sound. Single preparations do not determine it.
 5. Every state, and every mean of states, is positive and unital, and is read by one density, the only one.
note: Sib: the test at the end is the test of what was prepared; for merged families the number returned is a ratio of scores; several preparations with a record of which are read as the mean of their states; effects not run by themselves are not claimed. Research, not reviewed. No number here is called a chance. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheEffectOfARunWhatIsReturnedTheStateOfAFamilyOfPreparationsAndItsDensity
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_the_two_null_spaces_are_equal_with_families_and_the_full_readout_quotient_is_every_complex_map
import Definitions.Def_APFSib_DifferencesOfFamiliesOfRunsAndTheWalkBackOnFormalSums

set_option autoImplicit false

namespace APFSib.K2OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open scoped ComplexOrder

variable {n : ℕ}

theorem effectOf_one (w : List (RMove n)) : effectOf [w] = effect w := by simp [effectOf, effect, runNum]

theorem effectOf_is_the_mean (S : List (List (RMove n))) (hS : S ≠ []) :
    effectOf S = (1 / S.length : ℝ) • (S.map effect).sum := by
  have k : ∀ S : List (List (RMove n)), (S.map effect).sum = (S.length / 2 : ℝ) • 1 + (1 / 4 : ℝ) • (runNum S + (runNum S)ᴴ) := by
    intro S
    induction S with
    | nil => simp [runNum]
    | cons w S ih =>
        rw [List.map_cons, List.sum_cons, ih, show runNum (w :: S) = ract w + runNum S from rfl, conjTranspose_add, effect]
        push_cast [List.length_cons]
        module
  have hl : (S.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.2 hS).ne'
  have a : (1 / S.length : ℝ) * (S.length / 2) = 1 / 2 := by field_simp
  have b : (1 / S.length : ℝ) * (1 / 4) = 1 / (4 * S.length) := by field_simp
  rw [k, effectOf]
  conv_rhs => rw [smul_add, smul_smul, smul_smul, a, b]

theorem effect_is_between (w : List (RMove n)) : (effect w).PosSemidef ∧ (1 - effect w).PosSemidef := by
  have h := ract_unitary w
  have q : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have a : effect w = (1 / 4 : ℝ) • ((1 + ract w)ᴴ * (1 + ract w)) := by
    rw [conjTranspose_add, conjTranspose_one, add_mul, mul_add, mul_add, h, one_mul, one_mul, mul_one, effect]; module
  have b : 1 - effect w = (1 / 4 : ℝ) • ((1 - ract w)ᴴ * (1 - ract w)) := by
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, mul_sub, h, one_mul, one_mul, mul_one, effect]; module
  exact ⟨a ▸ (posSemidef_conjTranspose_mul_self _).smul q, b ▸ (posSemidef_conjTranspose_mul_self _).smul q⟩

/-- **1. The effect of every family of runs lies between nought and the unit.** -/
theorem effectOf_is_between (S : List (List (RMove n))) (hS : S ≠ []) :
    (effectOf S).PosSemidef ∧ (1 - effectOf S).PosSemidef := by
  have hl : (S.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.2 hS).ne'
  have q : (0 : ℝ) ≤ 1 / S.length := by positivity
  have sum : ∀ (f : List (RMove n) → Matrix (Fin n) (Fin n) ℂ) (S : List (List (RMove n))), (∀ w, (f w).PosSemidef) →
      ((S.map f).sum).PosSemidef := by
    intro f S hf
    induction S with
    | nil => simpa using PosSemidef.zero
    | cons w S ih => rw [List.map_cons, List.sum_cons]; exact (hf w).add ih
  have c : 1 - effectOf S = (1 / S.length : ℝ) • (S.map fun w => 1 - effect w).sum := by
    have : ∀ S : List (List (RMove n)), (S.map fun w => 1 - effect w).sum = (S.length : ℝ) • 1 - (S.map effect).sum := by
      intro S
      induction S with
      | nil => simp
      | cons w S ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]; push_cast [List.length_cons]; module
    rw [this, effectOf_is_the_mean S hS, smul_sub, smul_smul, one_div_mul_cancel hl, one_smul]
  exact ⟨effectOf_is_the_mean S hS ▸ (sum _ S fun w => (effect_is_between w).1).smul q,
    c ▸ (sum _ S fun w => (effect_is_between w).2).smul q⟩

theorem size_pos (P : Prep n) : 0 < twoEnded (famNum P.1) (famNum P.1) 1 := by
  have h : 0 < star (famNum P.1) ⬝ᵥ famNum P.1 := dotProduct_star_self_pos_iff.2 P.2
  have := (Complex.lt_def.1 h).1
  simpa [twoEnded] using this

theorem a_single_preparation_is_not_nothing (hn : 1 ≤ n) (p : Outs n) : famNum [p] ≠ 0 := by
  intro h
  have := congrFun h ⟨0, hn⟩
  rw [show famNum [p] = phases p by simp [famNum]] at this
  unfold phases at this
  cases h0 : p (⟨0, hn⟩, false) <;> cases h1 : p (⟨0, hn⟩, true) <;> simp [ph, h0, h1] at this

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

theorem twoEnded_adj (x : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : twoEnded x x Mᴴ = twoEnded x x M := by
  have : star x ⬝ᵥ (Mᴴ *ᵥ x) = star (star x ⬝ᵥ (M *ᵥ x)) := by
    rw [← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec, dotProduct_comm]
  simp [twoEnded, this]

include heps hT in
/-- **2. It is the state's reading of the runs' effect,** a number between nought and one. -/
theorem what_is_returned_is_the_states_reading (P : Prep n) (S : List (List (RMove n))) (hS : S ≠ []) :
    returned eps T P.1 S = stateOf P (effectOf S) ∧ 0 ≤ returned eps T P.1 S ∧ returned eps T P.1 S ≤ 1 := by
  have hs := size_pos P
  have hl : (S.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.2 hS).ne'
  have e : returned eps T P.1 S = stateOf P (effectOf S) := by
    unfold returned stateOf effectOf
    rw [runScore_eq eps T hT, runScore_eq eps T hT, show runNum [[]] = (1 : Matrix (Fin n) (Fin n) ℂ) by simp [runNum, ract]]
    rw [LinearMap.smul_apply, map_add, map_smul, map_smul, map_add, twoEnded_adj]
    simp only [smul_eq_mul]
    field_simp
    ring
  have pos : ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → 0 ≤ stateOf P A := fun A hA => by
    have := (Complex.le_def.1 (hA.dotProduct_mulVec_nonneg (famNum P.1))).1
    exact mul_nonneg (inv_nonneg.2 hs.le) (by simpa [twoEnded] using this)
  have b := effectOf_is_between S hS
  have one : stateOf P 1 = 1 := by simp only [stateOf, LinearMap.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hs.ne'
  refine ⟨e, e ▸ pos _ b.1, ?_⟩
  have := pos _ b.2
  rw [map_sub, one] at this
  rw [e]; linarith

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hT hC in
/-- **3. For one preparation and one run it is a share of a bill.** Prepare `x`, do the run, and run the test of `x`. The
run is there, inside the capacity, and what it pays, over the whole bill, is what `x` returns to the run. -/
theorem what_one_preparation_returns_is_the_share_of_the_whole_bill (he : 0 < e) (hn : 1 ≤ n) (w : List (RMove n))
    (x : StM m n) (hx : x.2 = ∅) :
    let p := readAgainst (m.outs n x.1)
    let l := holdsOf w ++ T p
    CtM m e C n x ⟨n, testWord l (marked (doneTo l p))⟩ ∧
      returned (e : ℝ) T [p] [w] = (calibration e n (resource n ⟨n, testWord l (marked (doneTo l p))⟩) : ℝ) /
        (calibration e n (resource n (whole n).val) : ℝ) := by
  intro p l
  obtain ⟨_, h2, h3⟩ := each_closed_experiment_is_one_run m e C hC T hT p w x hx
  obtain ⟨_, _, h4⟩ := each_closed_experiment_is_one_run m e C hC T hT p [] x hx
  refine ⟨h2, ?_⟩
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have nn : (0 : ℝ) < n := by exact_mod_cast hn
  have full : runScore (e : ℝ) T [p] [[]] [p] = e * n := by
    rw [h4]
    have t : marked (doneTo (holdsOf [] ++ T p) (readAgainst (m.outs n x.1))) = Finset.univ := by
      show marked (doneTo (T p) p) = _
      rw [hT p]; ext i; simp [marked]
    rw [t, bill, testWord_draws, the_whole_reading_costs_two_epsilon_a_ring]
    simp [Finset.card_univ]; ring
  have wb : (calibration e n (resource n (whole n).val) : ℝ) = 2 * (e * n) := by
    rw [the_whole_reading_costs_two_epsilon_a_ring]; push_cast; ring
  unfold returned
  rw [full, h3, wb]
  simp only [List.length_cons, List.length_nil]
  field_simp
  push_cast
  ring

include heps hT in
/-- **4. The certain effect.** Doing nothing returns one on every family of preparations; its effect is the unit; and the
unit is the only self-adjoint class that every state reads as one. Any closed run may come before it: a run's walk back,
the unit, and the run come to the unit. -/
theorem the_certain_effect :
    effectOf [([] : List (RMove n))] = 1 ∧ (∀ P : Prep n, returned eps T P.1 [[]] = 1) ∧
      (∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ P : Prep n, stateOf P E = 1) → E = 1) ∧
      ∀ w : List (RMove n), (ract w)ᴴ * 1 * ract w = 1 := by
  have u : effectOf [([] : List (RMove n))] = 1 := by
    rw [effectOf_one, effect, show ract ([] : List (RMove n)) = 1 from rfl, conjTranspose_one]; module
  have one : ∀ P : Prep n, stateOf P 1 = 1 := fun P => by
    simp only [stateOf, LinearMap.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ (size_pos P).ne'
  refine ⟨u, fun P => ?_, fun E hE h => ?_, fun w => by rw [Matrix.mul_one, ract_unitary]⟩
  · rw [(what_is_returned_is_the_states_reading eps heps T hT P _ (by simp)).1, u, one]
  · have z : ∀ P : List (Outs n), twoEnded (famNum P) (famNum P) (E - 1) = 0 := by
      intro P
      by_cases hP : famNum P = 0
      · rw [hP, twoEnded_zero_in]
      · have a := h ⟨P, hP⟩
        have b := one ⟨P, hP⟩
        have hs := size_pos ⟨P, hP⟩
        simp only [stateOf, LinearMap.smul_apply, smul_eq_mul] at a
        rw [map_sub, sub_eq_zero]
        field_simp at a
        exact a
    have sa : (E - 1)ᴴ = E - 1 := by rw [conjTranspose_sub, hE, conjTranspose_one]
    have cross : ∀ x y : Fin n → ℂ, twoEnded x y (E - 1) = twoEnded y x (E - 1) := by
      intro x y
      have : star y ⬝ᵥ ((E - 1) *ᵥ x) = star (star x ⬝ᵥ ((E - 1) *ᵥ y)) := by
        conv_lhs => rw [← sa]
        rw [← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec, dotProduct_comm]
      simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
      rw [this]; simp
    rw [← sub_eq_zero]
    refine the_scores_tell_maps_apart _ _ fun a p => ?_
    have s := z ([p] ++ [a])
    have zp := z [p]
    have za := z [a]
    rw [famNum_append, twoEnded_add_in, twoEnded_add_out, twoEnded_add_out, zp, za, cross (famNum [a])] at s
    simp only [show ∀ o : Outs n, famNum [o] = phases o from fun o => by simp [famNum]] at s
    rw [map_zero]; linarith

include hT in
/-- **5. The certain effect is no identity channel.** Read on a preparation, the certain effect is a process that draws
every output and pays the whole bill; the identity channel is the process that draws none and pays nothing. -/
theorem the_certain_effect_is_not_the_identity_channel (hn : 1 ≤ n) (p : Outs n) :
    drawn (testWord (T p) (marked (doneTo (T p) p))) = Finset.univ ∧
      calibration e n (resource n ⟨n, testWord (T p) (marked (doneTo (T p) p))⟩) = calibration e n (resource n (whole n).val) ∧
      drawn (Word.nil n) = ∅ ∧ calibration e n (resource n ⟨n, Word.nil n⟩) = 0 ∧
      testWord (T p) (marked (doneTo (T p) p)) ≠ Word.nil n := by
  have t : marked (doneTo (T p) p) = Finset.univ := by rw [hT p]; ext i; simp [marked]
  have d : drawn (testWord (T p) (marked (doneTo (T p) p))) = Finset.univ := by rw [testWord_draws, t]
  refine ⟨d, ?_, rfl, by rw [bill]; simp [drawn], fun h => ?_⟩
  · rw [bill, d, the_whole_reading_costs_two_epsilon_a_ring]
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
  · rw [h] at d
    have : (⟨⟨0, hn⟩, false⟩ : Rd n) ∈ (∅ : Finset (Rd n)) := by rw [show (∅ : Finset (Rd n)) = Finset.univ from d]; exact Finset.mem_univ _
    exact absurd this (Finset.notMem_empty _)

/-- **6. Physical realization.** Every self-adjoint class is a real combination of effects of single runs. And every one
whose entries are Gaussian whole numbers is itself in the effect of a family of runs: half the unit, and the class over
the number of runs. -/
theorem every_self_adjoint_class_is_run :
    (∀ A : Matrix (Fin n) (Fin n) ℂ, Aᴴ = A → A ∈ Submodule.span ℝ (Set.range (effect (n := n)))) ∧
      ∀ A : Matrix (Fin n) (Fin n) GaussianInt, Aᴴ = A → ∃ S : List (List (RMove n)), S ≠ [] ∧
        effectOf S = (1 / 2 : ℝ) • 1 + (1 / S.length : ℝ) • A.map GaussianInt.toComplex := by
  constructor
  · intro A hA
    obtain ⟨X, rfl⟩ := mat_onto A
    have k : ∀ X : Formal n, mat n X + (mat n X)ᴴ ∈ Submodule.span ℝ (Set.range (effect (n := n))) := by
      intro X
      have u : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Submodule.span ℝ (Set.range (effect (n := n))) :=
        Submodule.subset_span ⟨[], by rw [effect, show ract ([] : List (RMove n)) = 1 from rfl, conjTranspose_one]; module⟩
      induction every_formal_sum_is_of_runs X using Submodule.span_induction with
      | mem Y h =>
          obtain ⟨w, rfl⟩ := h
          rw [mat_run, show ract w + (ract w)ᴴ = (4 : ℝ) • effect w - (2 : ℝ) • 1 by rw [effect]; module]
          exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)) (Submodule.smul_mem _ _ u)
      | zero => simp
      | add Y Z _ _ hY hZ =>
          rw [map_add, conjTranspose_add, add_add_add_comm]; exact Submodule.add_mem _ hY hZ
      | smul r Y _ hY =>
          rw [map_smul, conjTranspose_smul, star_trivial, ← smul_add]; exact Submodule.smul_mem _ _ hY
    have := Submodule.smul_mem _ (1 / 2 : ℝ) (k X)
    rw [hA] at this
    convert this using 1; module
  · intro A hA
    obtain ⟨S, hS⟩ := every_doubled_map_is_a_familys A
    obtain ⟨t, ht⟩ := the_turn_right_round_is_a_run (n := n)
    refine ⟨[] :: t :: S, by simp, ?_⟩
    have num : runNum ([] :: t :: S) = (2 : ℤ) • A.map GaussianInt.toComplex := by
      rw [show runNum ([] :: t :: S) = ract [] + (ract t + runNum S) from rfl, ht, hS, show ract ([] : List (RMove n)) = 1 from rfl]; abel
    have sa : (A.map GaussianInt.toComplex)ᴴ = A.map GaussianInt.toComplex := by
      rw [← conjTranspose_map _ toComplex_semiconj, hA]
    have hl : ((([] : List (RMove n)) :: t :: S).length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by simp)
    rw [effectOf, num, conjTranspose_smul, sa, star_trivial, ← two_smul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, smul_smul]
    congr 2; push_cast; field_simp; norm_num

/-- **7. The preparations determine the order.** A self-adjoint class is positive exactly when every family of
preparations reads it as nought or more. -/
theorem preparations_determine_the_order (A : Matrix (Fin n) (Fin n) ℂ) (hA : Aᴴ = A) :
    A.PosSemidef ↔ ∀ P : Prep n, 0 ≤ stateOf P A := by
  constructor
  · intro h P
    have := (Complex.le_def.1 (h.dotProduct_mulVec_nonneg (famNum P.1))).1
    exact mul_nonneg (inv_nonneg.2 (size_pos P).le) (by simpa [twoEnded] using this)
  · intro h
    have fam : ∀ P : List (Outs n), 0 ≤ twoEnded (famNum P) (famNum P) A := by
      intro P
      by_cases hP : famNum P = 0
      · rw [hP, twoEnded_zero_in]
      · have := h ⟨P, hP⟩
        simp only [stateOf, LinearMap.smul_apply, smul_eq_mul] at this
        exact (mul_nonneg_iff_of_pos_left (inv_pos.2 (size_pos ⟨P, hP⟩))).1 this
    refine (states_determine_the_order A).2 ⟨hA, fun y => ?_⟩
    have scale : ∀ (r : ℝ) (v : Fin n → ℂ), twoEnded ((r : ℂ) • v) ((r : ℂ) • v) A = r * r * twoEnded v v A := by
      intro r v
      simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    have hlim := ((continuous_form A).tendsto y).comp (tendsto_rounded y)
    refine ge_of_tendsto' hlim fun k => ?_
    set g : Fin n → GaussianInt := fun j => ⟨round ((k : ℝ) * (y j).re), round ((k : ℝ) * (y j).im)⟩
    obtain ⟨P, hP⟩ := every_doubled_number_is_a_familys g
    have hv : ((k : ℂ)⁻¹) • (GaussianInt.toComplex ∘ g) = (((k : ℝ)⁻¹ * (1 / 2) : ℝ) : ℂ) • famNum P := by
      rw [hP]; funext j; simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]; push_cast; ring
    show 0 ≤ twoEnded (((k : ℂ)⁻¹) • (GaussianInt.toComplex ∘ g)) (((k : ℂ)⁻¹) • (GaussianInt.toComplex ∘ g)) A
    rw [hv, scale]
    exact mul_nonneg (mul_self_nonneg _) (fam P)

/-- **8. Order soundness.** A self-adjoint class that every family of preparations reads between nought and one lies
between nought and the unit; and classes read as nought or more that sum to the unit are a sound measurement. -/
theorem order_soundness :
    (∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ P : Prep n, 0 ≤ stateOf P E ∧ stateOf P E ≤ 1) →
      E.PosSemidef ∧ (1 - E).PosSemidef) ∧
    ∀ (s : Finset ℕ) (E : ℕ → Matrix (Fin n) (Fin n) ℂ), (∀ k ∈ s, (E k)ᴴ = E k) → ∑ k ∈ s, E k = 1 →
      (∀ k ∈ s, ∀ P : Prep n, 0 ≤ stateOf P (E k)) → ∀ k ∈ s, (E k).PosSemidef ∧ (1 - E k).PosSemidef := by
  have one : ∀ P : Prep n, stateOf P 1 = 1 := fun P => by
    simp only [stateOf, LinearMap.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ (size_pos P).ne'
  refine ⟨fun E hE h => ?_, fun s E hE hsum h k hk => ?_⟩
  · refine ⟨(preparations_determine_the_order E hE).2 fun P => (h P).1,
      (preparations_determine_the_order _ (by rw [conjTranspose_sub, hE, conjTranspose_one])).2 fun P => ?_⟩
    rw [map_sub, one]; linarith [(h P).2]
  · have hp : ∀ j ∈ s, (E j).PosSemidef := fun j hj => (preparations_determine_the_order _ (hE j hj)).2 (h j hj)
    refine ⟨hp k hk, ?_⟩
    rw [show 1 - E k = ∑ j ∈ s.erase k, E j by rw [← hsum, ← Finset.add_sum_erase s E hk, add_sub_cancel_left]]
    exact posSemidef_sum _ fun j hj => hp j (Finset.mem_of_mem_erase hj)

/-- **9. Single preparations do not determine it.** On two rings read, a class that every single preparation reads as
more than nought need not be positive. So merged preparations are what makes the order sound. -/
theorem single_preparations_do_not_determine_the_order :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, Aᴴ = A ∧ (∀ p : Outs 2, 0 < twoEnded (phases p) (phases p) A) ∧ ¬A.PosSemidef := by
  refine ⟨!![2, 0; 0, -1], ?_, fun p => ?_, fun h => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have u : ∀ r, star (phases p r) * phases p r = 1 := fun r => by
      unfold phases; cases p (r, false) <;> cases p (r, true) <;> simp [ph]
    have : star (phases p) ⬝ᵥ (!![(2 : ℂ), 0; 0, -1] *ᵥ phases p) = 1 := by
      have a : star (phases p) ⬝ᵥ (!![(2 : ℂ), 0; 0, -1] *ᵥ phases p) =
          2 * (star (phases p 0) * phases p 0) - star (phases p 1) * phases p 1 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply]; simp; ring
      rw [a, u, u]; norm_num
    show 0 < (star (phases p) ⬝ᵥ (!![(2 : ℂ), 0; 0, -1] *ᵥ phases p)).re
    rw [this]; simp
  · have := (Complex.le_def.1 (h.dotProduct_mulVec_nonneg (Pi.single 1 1))).1
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at this
    norm_num at this

theorem trace_against (x : Fin n → ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    (vecMulVec x (star x) * X).trace = star x ⬝ᵥ (X *ᵥ x) := by
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]

theorem density_facts (P : Prep n) : (density P).PosSemidef ∧ (density P).trace = 1 ∧
    ∀ X, stateOf P X = (density P * X).trace.re := by
  have hs := size_pos P
  have im0 : (star (famNum P.1) ⬝ᵥ famNum P.1).im = 0 :=
    ((Complex.le_def.1 (dotProduct_star_self_nonneg (famNum P.1))).2).symm
  have sz : twoEnded (famNum P.1) (famNum P.1) 1 = (star (famNum P.1) ⬝ᵥ famNum P.1).re := by simp [twoEnded]
  refine ⟨(posSemidef_vecMulVec_self_star _).smul (inv_nonneg.2 hs.le), ?_, fun X => ?_⟩
  · have t := trace_against (famNum P.1) 1
    rw [Matrix.mul_one, one_mulVec] at t
    rw [density, trace_smul, t, sz]
    rw [sz] at hs
    apply Complex.ext
    · rw [Complex.smul_re, smul_eq_mul, inv_mul_cancel₀ hs.ne']; simp
    · rw [Complex.smul_im, im0]; simp
  · rw [density, smul_mul_assoc, trace_smul, trace_against, Complex.smul_re]; rfl

/-- **10. Every state of the context extends.** The state of any families of preparations, one or several, is defined and
positive on the whole algebra, is one on the unit, and is read by one density; and that density is the only one that gives
what is returned to every run. -/
theorem every_state_extends_to_a_positive_one (L : List (Prep n)) (hL : L ≠ []) :
    stateOfMany L 1 = 1 ∧ (∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → 0 ≤ stateOfMany L A) ∧
      (densityOfMany L).PosSemidef ∧ (densityOfMany L).trace = 1 ∧ (∀ X, stateOfMany L X = (densityOfMany L * X).trace.re) ∧
      ∀ ρ : Matrix (Fin n) (Fin n) ℂ, ρ.PosSemidef → (∀ w : List (RMove n), (ρ * effect w).trace.re = stateOfMany L (effect w)) →
        ρ = densityOfMany L := by
  have hl : (L.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.2 hL).ne'
  have q : (0 : ℝ) ≤ 1 / L.length := by positivity
  have psd : (densityOfMany L).PosSemidef := by
    have : ∀ L : List (Prep n), ((L.map density).sum).PosSemidef := by
      intro L
      induction L with
      | nil => simpa using PosSemidef.zero
      | cons P L ih => rw [List.map_cons, List.sum_cons]; exact (density_facts P).1.add ih
    exact (this L).smul q
  have tr : (densityOfMany L).trace = 1 := by
    have : ∀ L : List (Prep n), ((L.map density).sum).trace = (L.length : ℂ) := by
      intro L
      induction L with
      | nil => simp
      | cons P L ih => rw [List.map_cons, List.sum_cons, trace_add, ih, (density_facts P).2.1]; push_cast [List.length_cons]; ring
    rw [densityOfMany, trace_smul, this, Complex.real_smul]
    have : (L.length : ℂ) ≠ 0 := by exact_mod_cast hl
    push_cast; field_simp
  have read : ∀ X, stateOfMany L X = (densityOfMany L * X).trace.re := by
    intro X
    have : ∀ L : List (Prep n), (L.map stateOf).sum X = ((L.map density).sum * X).trace.re := by
      intro L
      induction L with
      | nil => simp
      | cons P L ih => rw [List.map_cons, List.sum_cons, LinearMap.add_apply, ih, (density_facts P).2.2, List.map_cons, List.sum_cons,
          Matrix.add_mul, trace_add, Complex.add_re]
    rw [stateOfMany, densityOfMany, LinearMap.smul_apply, this, smul_mul_assoc, trace_smul, Complex.smul_re]
  refine ⟨by rw [read, Matrix.mul_one, tr]; rfl, fun A hA => ?_, psd, tr, read, fun ρ hρ h => ?_⟩
  · have : ∀ L : List (Prep n), 0 ≤ (L.map stateOf).sum A := by
      intro L
      induction L with
      | nil => simp
      | cons P L ih =>
          rw [List.map_cons, List.sum_cons, LinearMap.add_apply]
          have := (Complex.le_def.1 (hA.dotProduct_mulVec_nonneg (famNum P.1))).1
          exact add_nonneg (mul_nonneg (inv_nonneg.2 (size_pos P).le) (by simpa [twoEnded] using this)) ih
    exact mul_nonneg q (this L)
  · set D := ρ - densityOfMany L
    have hD : Dᴴ = D := by rw [conjTranspose_sub, hρ.1, psd.1]
    let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun X => (D * X).trace.re
        map_add' := fun X Y => by rw [Matrix.mul_add, trace_add, Complex.add_re]
        map_smul' := fun r X => by rw [Matrix.mul_smul, trace_smul, Complex.smul_re]; rfl }
    have zero : ∀ X ∈ Submodule.span ℝ (Set.range (effect (n := n))), f X = 0 := by
      intro X hX
      induction hX using Submodule.span_induction with
      | mem X h' =>
          obtain ⟨w, rfl⟩ := h'
          show (D * effect w).trace.re = 0
          rw [Matrix.sub_mul, trace_sub, Complex.sub_re, h w, read, sub_self]
      | zero => simp
      | add X Y _ _ hX hY => rw [map_add, hX, hY, add_zero]
      | smul r X _ hX => rw [map_smul, hX, smul_zero]
    have z := zero D ((every_self_adjoint_class_is_run (n := n)).1 D hD)
    have sq : (Dᴴ * D).trace = 0 := by
      apply Complex.ext
      · rw [hD]; exact z
      · have := (posSemidef_conjTranspose_mul_self D).trace_nonneg
        exact ((Complex.le_def.1 this).2).symm
    exact sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 sq)

end APFSib.K2OnTheOccupant

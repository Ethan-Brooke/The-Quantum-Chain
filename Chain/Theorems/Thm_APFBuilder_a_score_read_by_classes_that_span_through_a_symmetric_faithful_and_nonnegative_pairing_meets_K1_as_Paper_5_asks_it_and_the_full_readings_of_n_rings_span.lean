/-
name: APFBuilder_a_score_read_by_classes_that_span_through_a_symmetric_faithful_and_nonnegative_pairing_meets_K1_as_Paper_5_asks_it_and_the_full_readings_of_n_rings_span
title: A score read by classes that span, through a symmetric, faithful and nonnegative pairing, meets K1 as Paper 5 asks it, and the full readings of n rings span
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 22 December 2026 (MSG builder 612), on the author's word of 08:01 Pacific:
 "No, I want k1 discharged, let's finish this"; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Take a score of completed tests with completed preparations, read off by classes that span a space, through a symmetric, faithful
    and nonnegative bilinear pairing. Then on the spaces built from the score alone there is one bilinear pairing that gives it back.
    It is nondegenerate. One linear map carries each completed preparation to the completed test in the opposite role. The diagonal so
    read is nonnegative and faithful. The ledger form is the pairing itself, and no part of it alternates.
 2. The full readings of n rings span every number on them.
 3. Where one ring's knock leads from each state to a state, every outputs are shown by some state, and every full reading against
    ring 0 is met.
note: Paper 5 Supplement v7.33, section 44 (K1) and its theorem of the ordered score. Row 4043 has the spaces for the words of the ring moves; here they are built on any completed classes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_K1AsPaper5AsksItOfAScoreOnCompletedClassesTheTwoSpacesBuiltFromTheScoreAloneAndTheirClasses

set_option autoImplicit false

namespace APFBuilder.K1Closed

open APFPaper5.K1 APFSib.K1Finish APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K1FromTheTable APFBuilder.K1OnHeldRings

open APFSib.MobiusOccupant.ContextHoldReach APFAuditor.Home275 APFAuditor.Table277

section Typed

variable {Q : Type*}

/-- Two linear maps that agree on every completed preparation are the same. -/
theorem fixed_on_classes {V : Type*} [AddCommGroup V] [Module ℝ V] (N : Submodule ℝ (Q →₀ ℝ))
    (f g : ((Q →₀ ℝ) ⧸ N) →ₗ[ℝ] V)
    (h : ∀ p, f (Submodule.Quotient.mk (Finsupp.single p 1)) = g (Submodule.Quotient.mk (Finsupp.single p 1))) : f = g := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_)
  exact h p

/-- **1. Any score read off by classes that span, through a symmetric, faithful and nonnegative pairing, meets K1.** -/
theorem a_score_read_by_classes_that_span_meets_K1 {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : Q → V)
    (span : Submodule.span ℝ (Set.range φ) = ⊤) (F : V → V → ℝ) (bil : IsBilinear F) (non : IsNondegenerate F)
    (sym : ∀ x y, F x y = F y x) (diag : ∀ x, 0 ≤ F x x ∧ (F x x = 0 → x = 0)) :
    K1Holds fun e p => F (φ e) (φ p) := by
  set s : Q → Q → ℝ := fun e p => F (φ e) (φ p) with hs
  let L := Finsupp.linearCombination ℝ φ
  let B := asMap F bil
  have sur : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]; exact span
  have r1 : ∀ x e, prepReads s x e = F (φ e) (L x) := by
    intro x e
    have : ((LinearMap.proj e).comp (prepReads s) : (Q →₀ ℝ) →ₗ[ℝ] ℝ) = (B (φ e)).comp L := by
      refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
      simp [prepReads, L, B, asMap, hs]
    exact LinearMap.congr_fun this x
  have r2 : ∀ x p, testReads s x p = F (φ p) (L x) := by
    intro x p
    have : ((LinearMap.proj p).comp (testReads s) : (Q →₀ ℝ) →ₗ[ℝ] ℝ) = (B (φ p)).comp L := by
      refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
      simp only [testReads, L, B, asMap, hs, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.proj_apply,
        Finsupp.linearCombination_single, one_smul, LinearMap.mk₂_apply]
      exact sym _ _
    exact LinearMap.congr_fun this x
  have dead : ∀ v, (∀ e, F (φ e) v = 0) → v = 0 := by
    intro v h
    refine non.2 v fun w => ?_
    have hw : w ∈ Submodule.span ℝ (Set.range φ) := by rw [span]; trivial
    have : Submodule.span ℝ (Set.range φ) ≤ LinearMap.ker (B.flip v) := by
      rw [Submodule.span_le]; rintro _ ⟨e, rfl⟩; exact h e
    exact this hw
  have k1 : LinearMap.ker (prepReads s) = LinearMap.ker L := by
    ext x; rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro h; exact dead _ fun e => by rw [← r1, h]; rfl
    · intro h; funext e; rw [r1, h]; simpa using bil.2.2.2 0 (φ e) 0
  have k2 : LinearMap.ker (testReads s) = LinearMap.ker L := by
    ext x; rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro h; exact dead _ fun e => by rw [← r2, h]; rfl
    · intro h; funext e; rw [r2, h]; simpa using bil.2.2.2 0 (φ e) 0
  let q := L.quotKerEquivOfSurjective sur
  let eP : VP s ≃ₗ[ℝ] V := (Submodule.quotEquivOfEq _ _ k1).trans q
  let eE : VE s ≃ₗ[ℝ] V := (Submodule.quotEquivOfEq _ _ k2).trans q
  have cP : ∀ p, eP (prepClass s p) = φ p := by
    intro p
    show q (Submodule.quotEquivOfEq _ _ k1 (Submodule.Quotient.mk _)) = _
    rw [Submodule.quotEquivOfEq_mk]
    show L (Finsupp.single p 1) = _
    simp [L]
  have cE : ∀ e, eE (testClass s e) = φ e := by
    intro e
    show q (Submodule.quotEquivOfEq _ _ k2 (Submodule.Quotient.mk _)) = _
    rw [Submodule.quotEquivOfEq_mk]
    show L (Finsupp.single e 1) = _
    simp [L]
  let P : VE s → VP s → ℝ := fun e p => F (eE e) (eP p)
  have hP : IsBilinear P :=
    ⟨fun e e' p => by simp only [P, map_add, bil.1], fun r e p => by simp only [P, map_smul, bil.2.1],
      fun e p p' => by simp only [P, map_add, bil.2.2.1], fun r e p => by simp only [P, map_smul, bil.2.2.2]⟩
  refine ⟨P, eP.trans eE.symm, fun e p => by simp only [P, cP, cE, hs], hP, ⟨fun e h => ?_, fun p h => ?_⟩,
    fun F' b' l' => ?_, fun p => ?_, fun θ' h' => ?_, ⟨fun x => ?_, fun x h => ?_⟩, fun x y => ?_, fun x y => ?_⟩
  · exact eE.map_eq_zero_iff.1 (non.1 _ fun v => by simpa [P] using h (eP.symm v))
  · exact eP.map_eq_zero_iff.1 (non.2 _ fun v => by simpa [P] using h (eE.symm v))
  · have : asMap F' b' = asMap P hP := by
      refine fixed_on_classes _ _ _ fun e => fixed_on_classes _ _ _ fun p => ?_
      exact (l' e p).trans (show s e p = F (eE (testClass s e)) (eP (prepClass s p)) by rw [cE, cP])
    funext e p
    exact LinearMap.congr_fun (LinearMap.congr_fun this e) p
  · rw [LinearEquiv.trans_apply, cP, ← cE, LinearEquiv.symm_apply_apply]
  · refine LinearEquiv.toLinearMap_injective (fixed_on_classes _ _ _ fun p => ?_)
    refine (h' p).trans ?_
    show _ = (eP.trans eE.symm) (prepClass s p)
    rw [LinearEquiv.trans_apply, cP, ← cE, LinearEquiv.symm_apply_apply]
  · simp only [P, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]; exact (diag _).1
  · simp only [P, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at h
    exact eP.map_eq_zero_iff.1 ((diag _).2 h)
  · simp only [ledgerForm, P, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [sym (eP y) (eP x)]; ring
  · simp only [orientationForm, P, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [sym (eP y) (eP x)]; ring

end Typed

section Readings

variable {n : ℕ}

/-- **2. The full readings of `n` rings span every number on them.** -/
theorem full_readings_span : Submodule.span ℝ (Set.range (phases : Outs n → Fin n → ℂ)) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  have mem : ∀ o : Outs n, phases o ∈ Submodule.span ℝ (Set.range (phases : Outs n → Fin n → ℂ)) := fun o =>
    Submodule.subset_span ⟨o, rfl⟩
  have re : ∀ r, (Pi.single r (1 : ℂ) : Fin n → ℂ) ∈ Submodule.span ℝ (Set.range (phases : Outs n → Fin n → ℂ)) := by
    intro r
    have h := Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.add_mem _ (mem fun _ => false) (mem (opposed r)))
    rw [twoInputs, ← two_smul ℝ, smul_smul] at h
    simpa using h
  have im : ∀ r, (Pi.single r Complex.I : Fin n → ℂ) ∈ Submodule.span ℝ (Set.range (phases : Outs n → Fin n → ℂ)) := by
    intro r
    have h := Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.add_mem _ (mem fun p => decide (p.1 = r) && !p.2)
      (mem fun p => if p.1 = r then !p.2 else true))
    have e : phases (fun p : Fin n × Bool => decide (p.1 = r) && !p.2) + phases (fun p => if p.1 = r then !p.2 else true) =
        (Pi.single r Complex.I : Fin n → ℂ) + Pi.single r Complex.I := by
      funext j
      by_cases h : j = r
      · subst h; simp [phases, ph]
      · simp [phases, ph, h]
    rw [e, ← two_smul ℝ, smul_smul] at h
    simpa using h
  have sum : z = ∑ r, ((z r).re • (Pi.single r (1 : ℂ) : Fin n → ℂ) + (z r).im • (Pi.single r Complex.I : Fin n → ℂ)) := by
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero]
    rw [Finset.sum_eq_single j]
    · simp [Complex.re_add_im]
    · intro r _ hr; simp [Ne.symm hr]
    · simp
  rw [sum]
  exact Submodule.sum_mem _ fun r _ => Submodule.add_mem _ (Submodule.smul_mem _ _ (re r)) (Submodule.smul_mem _ _ (im r))

/-- One ring knocked up to three times shows any two outputs, and the other rings are as they were. -/
theorem some_knocks_of_one_ring_show_any_two_outputs (r : Fin n) (o : Outs n) (a b : Bool) :
    ∃ m, ((one r)^[m] o) (r, false) = a ∧ ((one r)^[m] o) (r, true) = b ∧
      ∀ j, j ≠ r → ∀ c, ((one r)^[m] o) (j, c) = o (j, c) := by
  have other : ∀ m, ∀ j, j ≠ r → ∀ c, ((one r)^[m] o) (j, c) = o (j, c) := by
    intro m j hj c
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply']; simp [one, hj, ih]
  have go : ∃ m, ((one r)^[m] o) (r, false) = a ∧ ((one r)^[m] o) (r, true) = b := by
    cases h0 : o (r, false) <;> cases h1 : o (r, true) <;> cases a <;> cases b <;>
      first
        | (refine ⟨0, ?_, ?_⟩ <;> (simp [h0, h1]; done))
        | (refine ⟨1, ?_, ?_⟩ <;> (simp [one, cknock, h0, h1]; done))
        | (refine ⟨2, ?_, ?_⟩ <;> (simp [Function.iterate_succ, one, cknock, h0, h1]; done))
        | (refine ⟨3, ?_, ?_⟩ <;> simp [Function.iterate_succ, one, cknock, h0, h1])
  obtain ⟨m, h0, h1⟩ := go
  exact ⟨m, h0, h1, other m⟩

/-- **3. Where one ring's knock leads from each state to a state, every outputs are shown by some state.** -/
theorem every_outputs_are_shown {X : Type*} (rings : X → Outs n) (knocks : ∀ r x, ∃ y, rings y = one r (rings x))
    (x₀ : X) (o : Outs n) : ∃ y, rings y = o := by
  classical
  have many : ∀ r x m, ∃ y, rings y = (one r)^[m] (rings x) := by
    intro r x m
    induction m with
    | zero => exact ⟨x, rfl⟩
    | succ m ih =>
        obtain ⟨y, hy⟩ := ih
        obtain ⟨z, hz⟩ := knocks r y
        exact ⟨z, by rw [hz, hy, Function.iterate_succ_apply']⟩
  have some : ∀ S : Finset (Fin n), ∃ y, ∀ r ∈ S, ∀ b, rings y (r, b) = o (r, b) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨x₀, fun r hr => absurd hr (Finset.notMem_empty r)⟩
    | insert r S hr ih =>
        obtain ⟨y, hy⟩ := ih
        obtain ⟨m, h0, h1, h2⟩ := some_knocks_of_one_ring_show_any_two_outputs r (rings y) (o (r, false)) (o (r, true))
        obtain ⟨z, hz⟩ := many r y m
        refine ⟨z, fun j hj b => ?_⟩
        rw [hz]
        rcases Finset.mem_insert.1 hj with rfl | hj
        · cases b
          · exact h0
          · exact h1
        · rw [h2 j (fun e => hr (e ▸ hj)) b, hy j hj b]
  obtain ⟨y, hy⟩ := some Finset.univ
  exact ⟨y, funext fun p => hy p.1 (Finset.mem_univ _) p.2⟩

/-- Some outputs of one more ring read as given against ring 0. -/
theorem some_outputs_read_as_given (v : Outs n) : ∃ o : Outs (n + 1), readAgainst o = v := by
  refine ⟨fun p => Fin.cases (motive := fun _ => Bool) false (fun r => v (r, p.2)) p.1, funext fun p => ?_⟩
  exact (read_against_one_more_ring_the_common_knock_changes_nothing _).2.2 rfl rfl p

end Readings

end APFBuilder.K1Closed

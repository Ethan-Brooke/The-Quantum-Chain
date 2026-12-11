/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper10_Paper_10s_first_jet_geometry_carried_into_the_tree_first_jets_realize_the_quotient_the_carrier_has_rank_two_and_the_quarter_turn_done_twice_is_the_reverse
title: Paper 10's first jet geometry, carried into the tree: first jets realize the jet quotient, the carrier has
 rank two, and the quarter turn done twice is the reverse
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 14:32 Pacific: "Lets reveiw todays progress on k3 and
 the larger quantum route. where does our work fit, and can we start adding it to the tree?". A direction; not a
 ruling. Carried from Paper 10's Lean, copied from the author's computer at __APF Library/Prove2Me/Paper10 on
 2026-12-04 and built unchanged beside the tree by this seat's pass 356 (NOTE of pass 356).
 Paper 10's file Paper10/FirstJetGeometryProofs.lean (sha256
 b5257550fee0b868908812593ece73a96342a010d2579dbb319450ddba3da984). Its definitions are in
 Def_APFPaper10_FirstJetGeometryOfPaper10WithItsAffineCurveMadePublic.
status: PROVED, as in Paper 10. Carried with this header added, its import pointed at the definitions file above,
 and its two private declarations moved there. Six proof lines are changed only to clear the linter: `ext z`
 to `ext` four times, and `<;> norm_num` after two `convert!` to a plain `norm_num` on the next line. Every
 statement is Paper 10's, unchanged.
statement: in words, Paper 10's. (affine_first_jet) the straight curve has the first jet it is built from.
 (first_jet_realizable) every pair is a first jet. (first_jet_quotient_realization) the jet quotient is the
 pairs. (rank_one_reading_has_kernel) one linear reading loses something. (linear_carrier_dimension_bound) a
 carrier the pairs go into without loss has rank two at least. (opposite_germs_separated) t and -t have one
 value and two first jets. (higher_order_information_boundary) t times t and its negative have one first jet
 and are different. (jet_map_linearization) the jet map at a fixed point is first order a scaling.
 (signed_comparison_quotient) the signed comparison's kernel is the diagonal, and its quotient is a line.
 (diagonal_lift_laws) the diagonal scalings compose and commute with the quarter turn, and the quarter turn done
 twice is the reverse. (minimum_complete_first_order_carrier) the three together.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper10_FirstJetGeometryOfPaper10WithItsAffineCurveMadePublic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace APFPaper10.FirstJetGeometry

theorem affine_first_jet (q v : ℝ) :
    HasDerivAt (fun t : ℝ => q + v*t) v 0 ∧ firstJet (fun t => q + v*t) = (q,v) := by
  exact ⟨affine_derivative q v, by simp [firstJet,(affine_derivative q v).deriv]⟩

theorem first_jet_realizable (z : ℝ × ℝ) :
    ∃ f : Curve, firstJet f.val = z := by
  exact ⟨affineCurve z, (affine_first_jet z.1 z.2).2⟩

theorem first_jet_quotient_realization :
    ∃ e : Quotient jetSetoid ≃ (ℝ × ℝ), ∀ f : Curve,
      e (Quotient.mk jetSetoid f) = firstJet f.val := by
  refine ⟨Setoid.quotientKerEquivOfRightInverse (fun f : Curve => firstJet f.val) affineCurve ?_,?_⟩
  · intro z
    exact (affine_first_jet z.1 z.2).2
  · intro f
    rfl

theorem rank_one_reading_has_kernel (a b : ℝ) :
    ∃ z : ℝ × ℝ, z ≠ 0 ∧ linearReading a b z = 0 := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact ⟨(1,0),by norm_num,by simp [linearReading,ha,hb]⟩
    · refine ⟨(b,-a),?_,?_⟩
      · intro h
        exact hb (congrArg Prod.fst h)
      · simp [linearReading]
        ring
  · refine ⟨(b,-a),?_,?_⟩
    · intro h
      have hs := congrArg Prod.snd h
      simp only [Prod.snd_zero,neg_eq_zero] at hs
      exact ha hs
    · simp [linearReading]
      ring

theorem linear_carrier_dimension_bound {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (f : (ℝ × ℝ) →ₗ[ℝ] V) (hf : Function.Injective f) :
    2 ≤ Module.finrank ℝ V := by
  have h := LinearMap.finrank_le_finrank_of_injective hf
  simpa using h

theorem opposite_germs_separated :
    (firstJet (fun t : ℝ => t)).1 = (firstJet (fun t : ℝ => -t)).1 ∧
    firstJet (fun t : ℝ => t) ≠ firstJet (fun t : ℝ => -t) := by
  have hp : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have hn : HasDerivAt (fun t : ℝ => -t) (-1) 0 := hp.neg
  constructor
  · simp [firstJet]
  · norm_num [firstJet,hp.deriv,hn.deriv]

theorem higher_order_information_boundary :
    firstJet (fun t : ℝ => t*t) = firstJet (fun t : ℝ => -(t*t)) ∧
    (fun t : ℝ => t*t) ≠ (fun t : ℝ => -(t*t)) := by
  have hp : HasDerivAt (fun t : ℝ => t*t) 0 0 := by
    convert! (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ)) using 1
    norm_num
  have hn : HasDerivAt (fun t : ℝ => -(t*t)) 0 0 := by
    convert! hp.neg using 1
    norm_num
  constructor
  · simp [firstJet,hp.deriv,hn.deriv]
  · intro h
    have h1 := congrFun h 1
    norm_num at h1

theorem jet_map_linearization (f : ℝ → ℝ) (a b : ℝ)
    (hf : HasDerivAt f a 0) (hdf : HasDerivAt (deriv f) b 0) (hzero : f 0 = 0) :
    jetMap f (0,0) = 0 ∧
    HasFDerivAt (jetMap f) (a • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0,0) := by
  constructor
  · simp [jetMap,hzero]
  · have h1 := hf.hasFDerivAt.comp (0,0) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have h2 := hdf.hasFDerivAt.comp (0,0) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have h3 := h2.mul (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0,0)))
    have h := h1.prodMk h3
    convert! h using 1
    ext <;> simp [hf.deriv,Function.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,mul_comm]

theorem signed_comparison_quotient :
    (∀ z : ℝ × ℝ, z ∈ LinearMap.ker signedComparison ↔ ∃ t : ℝ, z = (t,t)) ∧
    (∃ e : ((ℝ × ℝ) ⧸ LinearMap.ker signedComparison) ≃ₗ[ℝ] ℝ,
      ∀ z, e (Submodule.Quotient.mk z) = z.1 - z.2) := by
  constructor
  · intro z
    simp only [LinearMap.mem_ker,signedComparison,LinearMap.sub_apply,LinearMap.fst_apply,LinearMap.snd_apply,sub_eq_zero]
    constructor
    · intro h
      exact ⟨z.1,Prod.ext rfl h.symm⟩
    · rintro ⟨t,rfl⟩
      rfl
  · have hs : Function.Surjective signedComparison := by
      intro x
      exact ⟨(x,0),by simp [signedComparison]⟩
    refine ⟨signedComparison.quotKerEquivOfSurjective hs,?_⟩
    intro z
    rw [LinearMap.quotKerEquivOfSurjective_apply_mk]
    rfl

theorem diagonal_lift_laws (a b : ℝ) :
    diagonal 1 = LinearMap.id ∧
    (diagonal b).comp (diagonal a) = diagonal (b*a) ∧
    (diagonal a).comp quarterTurn = quarterTurn.comp (diagonal a) ∧
    quarterTurn.comp quarterTurn = -LinearMap.id := by
  constructor
  · simp [diagonal]
  constructor
  · ext <;> simp [diagonal,mul_smul]
  constructor
  · ext <;> simp [diagonal,quarterTurn]
  · ext <;> simp [quarterTurn]

theorem minimum_complete_first_order_carrier :
    (∃ e : Quotient jetSetoid ≃ (ℝ × ℝ), ∀ f : Curve,
      e (Quotient.mk jetSetoid f) = firstJet f.val) ∧
    Module.finrank ℝ (ℝ × ℝ) = 2 ∧
    (∀ f : (ℝ × ℝ) →ₗ[ℝ] ℝ, ¬ Function.Injective f) := by
  refine ⟨first_jet_quotient_realization,by simp,?_⟩
  intro f hf
  have h := linear_carrier_dimension_bound f hf
  norm_num at h

end APFPaper10.FirstJetGeometry

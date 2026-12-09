/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper10_FirstJetGeometryOfPaper10WithItsAffineCurveMadePublic
title: Paper 10's first jet geometry: the first jet, curves, the jet setoid, the jet map, linear readings, the
 diagonal, the signed comparison, the quarter turn, and the affine curve of a first jet
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 14:32 Pacific: "Lets reveiw todays progress on k3 and
 the larger quantum route. where does our work fit, and can we start adding it to the tree?". A direction; not a
 ruling. Carried from Paper 10's Lean, copied from the author's computer at __APF Library/Prove2Me/Paper10 on
 2026-12-04 and built unchanged beside the tree by this seat's pass 356 (NOTE of pass 356).
 Paper 10's file Definitions/Def_APFPaper10_FirstJetGeometry.lean (sha256
 e048c1ee3307038bed61bd05ad83e91472f4f4bb376517ec176c4b28fdd3820d) and the private lemma `affine_derivative`
 and private def `affineCurve` of its Paper10/FirstJetGeometryProofs.lean (sha256
 b5257550fee0b868908812593ece73a96342a010d2579dbb319450ddba3da984).
status: Paper 10's definitions, carried with this header added. `affine_derivative` and `affineCurve` are Paper 10's
 private declarations with `private` taken off, the lemma made a theorem. Nothing else is changed.
statement: in words. (firstJet) a curve's value and slope at nought. (Curve) a curve with a slope at nought.
 (jetSetoid) two curves are alike when their first jets agree. (jetMap) a map's action on first jets.
 (linearReading) a reading of a jet's two parts. (diagonal) a common scaling. (signedComparison) the first part
 less the second. (quarterTurn) (a, b) to (-b, a). (affine_derivative, affineCurve) the straight curve with a
 given first jet.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Setoid.Basic

set_option autoImplicit false

namespace APFPaper10.FirstJetGeometry

noncomputable def firstJet (f : ℝ → ℝ) : ℝ × ℝ := (f 0, deriv f 0)

abbrev Curve := {f : ℝ → ℝ // DifferentiableAt ℝ f 0}

noncomputable def jetSetoid : Setoid Curve := Setoid.ker (fun f => firstJet f.val)

noncomputable def jetMap (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (f z.1, deriv f z.1 * z.2)

noncomputable def linearReading (a b : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ

noncomputable def diagonal (a : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  a • LinearMap.id

def signedComparison : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ

def quarterTurn : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (-z.2,z.1)
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' a x := by ext <;> simp

/-- Paper 10's affine curve of a first jet, private there, made public here with the lemma it needs. -/
theorem affine_derivative (q v : ℝ) : HasDerivAt (fun t : ℝ => q + v*t) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul v).const_add q

def affineCurve (z : ℝ × ℝ) : Curve :=
  ⟨fun t => z.1 + z.2*t, (affine_derivative z.1 z.2).differentiableAt⟩

end APFPaper10.FirstJetGeometry

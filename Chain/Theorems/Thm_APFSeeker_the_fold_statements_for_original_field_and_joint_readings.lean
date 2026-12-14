/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_the_fold_statements_for_original_field_and_joint_readings
title: Fold in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, Fold141.lean and its original source and build records.
statement: Even access to every planar result on the supplied tube links cannot predict the specified third-axis reading of every incoming field.
-/
import Definitions.Def_APFSeeker_TheFoldForOriginalFieldAndJointReadings

set_option autoImplicit false

namespace Seeker.Fold141

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

open APFOne.AWaysCarrying APFOne.TheHandOfAPlace

open Seeker.Arrow139 Seeker.WorldArrow139

/-- Even access to every planar result on the supplied tube links cannot predict
the specified third-axis reading of every incoming field. -/
theorem noPlanarReader : ¬ ∃ d : PlaneReadings → Num4, ∀ f, d (readings f) = crossing f := by
  rintro ⟨d,h⟩
  let f : V3 → Num4 := onlyAt ⟨0,0,-1⟩ ⟨1,0,0,-1⟩
  have eq : readings (seenOtherSide f) = readings f := by
    funext w p
    exact tubeAtPlane w.val w.property f p.val p.property
  have e := congrArg d eq
  rw [h,h] at e
  have a : crossing f = ⟨0,2,0,0⟩ := actualWorldControl.2.1
  have b : crossing (seenOtherSide f) = ⟨0,0,0,0⟩ := actualWorldControl.2.2
  rw [a,b] at e
  exact (by decide : (⟨0,0,0,0⟩ : Num4) ≠ ⟨0,2,0,0⟩) e

end Seeker.Fold141

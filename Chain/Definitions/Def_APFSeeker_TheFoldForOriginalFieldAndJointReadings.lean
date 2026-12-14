/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_TheFoldForOriginalFieldAndJointReadings
title: Fold in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, Fold141.lean and its original source and build records.
statement: Defines fold data for original field and joint readings, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_complete_planar_world_words_agree_on_a_pair_separated_by_one_transverse_test

set_option autoImplicit false

namespace Seeker.Fold141

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

open APFOne.AWaysCarrying APFOne.TheHandOfAPlace

open Seeker.Arrow139 Seeker.WorldArrow139

abbrev PlaneWord := {w : List WorldStep // ∀ a ∈ w, inPlane a}

abbrev PlaneSite := {p : V3 // p.z = 0}

abbrev PlaneReadings := PlaneWord → PlaneSite → Num4

def readings (f : V3 → Num4) : PlaneReadings := fun w p => runW tubeLinks w.val f p.val

def crossing (f : V3 → Num4) : Num4 :=
  runW tubeLinks [.tick 2, .knockAt ⟨0,0,0⟩] f ⟨0,0,0⟩

end Seeker.Fold141

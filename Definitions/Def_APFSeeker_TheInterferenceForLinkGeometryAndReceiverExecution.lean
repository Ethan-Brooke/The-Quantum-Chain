/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheInterferenceForLinkGeometryAndReceiverExecution
title: Interference in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Interference142.lean and its original source and build records.
statement: Defines interference data for link geometry and receiver execution, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_geometry_statements_for_link_geometry_and_receiver_execution
import Definitions.Def_APFOne_AWaysCarryingThroughAnyLinksTheWorldsOwnStepsTickMakingCommonKnockAndTheOccupantsKnockTheirRunAndTheNumberHeldAloneRunAndReadThere
import Theorems.Thm_APFSeeker_the_rect_statements_for_original_field_and_joint_readings

set_option autoImplicit false

namespace Seeker.Interference142

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links

open APFOne.AWaysCarrying APFOne.Quarter

open Seeker.Patterns139

def pickup : V3 := ⟨0,2,2⟩

def detector : V3 := ⟨1,2,4⟩

abbrev zN : Num4 := ⟨0,0,0,0⟩

def five (A : ℤ → ℤ → ZMod 4) (u v : ℤ) : Num4 :=
  runW (links A) [.tick 1,.tick 2,.tick 0,.tick 1,.tick 2]
    (onlyAt pickup ⟨0,0,u,v⟩) detector

def mix (a b : ZMod 4) (u v : ℤ) : Num4 :=
  let q : Num4 := ⟨0,0,u,v⟩
  let up := trueFrom (relay q) zN
  let dn := trueFrom zN (relay q)
  let go := fun n => trueFrom (relay n) zN
  let joint := trueFrom (iPow b (relay (go (go dn)))) (iPow (-a) (relay (go (go up))))
  go joint

end Seeker.Interference142

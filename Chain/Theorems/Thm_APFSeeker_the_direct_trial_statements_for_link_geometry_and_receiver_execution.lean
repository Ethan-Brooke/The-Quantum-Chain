/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_direct_trial_statements_for_link_geometry_and_receiver_execution
title: Direct trial in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, DirectTrial142.lean and its original source and build records.
statement: Establishes direct trial results for link geometry and receiver execution, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_trial_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_twenty_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.DirectTrial142

open APFOne APFOne.Quarter APFPaper1.Continuation

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.TrialField140 (liftRoom)

open Seeker.Pair083 (named83)

theorem selected (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (shear : Bool) :
    let L := Geometry142.link shear
    let x := liftRoom L (start site b named83)
    HeldGrid138.OriginalRun C hr b k ∧
    (InClassQO C gTwo x ⟨gTwo,Trial142.full k⟩ ↔ shear = true ∧ 4 ≤ cap C gTwo) ∧
    (∀ ε : NNReal, Price086.bill86 ε (Trial142.full k) = 4 * ε) := by
  intro L x
  obtain ⟨service,_,_,_,_,bill,ad,_⟩ := Trial142.named C hc hr b k L
  exact ⟨service,ad.trans (and_congr_left fun _ => Native142.twentyOpen shear),bill⟩

end Seeker.DirectTrial142

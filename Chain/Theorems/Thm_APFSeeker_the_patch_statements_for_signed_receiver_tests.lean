/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_patch_statements_for_signed_receiver_tests
title: Patch in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Patch161.lean and its original source and build records.
statement: Reading the equal-sign port as agreement with the first rectangle is correct exactly when the reached-row reference sign matches that first reading.
-/
import Definitions.Def_APFSeeker_ThePatchForSignedReceiverTests

set_option autoImplicit false

namespace Seeker.Patch161

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid Seeker.Impulse161 Seeker.Response161

open Seeker.Basis161 (axes dst)

theorem responseTable (reference target : Bool) :
    lowerGain reference target false = (if reference = target then (-2,0) else (0,0)) ∧
    lowerGain reference target true = (if reference = target then (0,0) else (0,4)) := by
  cases reference <;> cases target <;> decide +kernel

theorem values (reference target : Bool) :
    let L := link reference target
    Rect616.vertical L 2 0 0 = 1 ∧ Rect616.vertical L 2 (-4) 0 = sign reference ∧
      Rect616.vertical L 4 (-4) 0 = sign target := by
  cases reference <;> cases target <;> decide +kernel

private theorem litIff (reference target offer : Bool) :
    lit false (response (Word160.detector .across) (link reference target) axes (dst offer)) ↔
      offer = (reference ^^ target) := by
  change ((lowerGain reference target offer).1 ≠ 0 ∨ (lowerGain reference target offer).2 ≠ 0) ↔ _
  obtain ⟨u,c⟩ := responseTable reference target
  cases reference <;> cases target <;> cases offer <;> simp [u,c]

theorem guard (reference target offer : Bool) (f : JField) :
    openFirstAt (dst offer) false
      (runField (link reference target) axes (madeFirstF (Word160.detector .across) false f)) ↔
    openFirstAt (Word160.detector .across) false f ∧ offer = (reference ^^ target) := by
  rw [openIff,litIff]

/-- Reading the equal-sign port as agreement with the first rectangle is
correct exactly when the reached-row reference sign matches that first reading. -/
theorem referenceIff (reference target : Bool) :
    let L := link reference target
    (((reference ^^ target) = false ↔ Rect616.vertical L 2 0 0 = Rect616.vertical L 4 (-4) 0) ↔
       Rect616.vertical L 2 0 0 = Rect616.vertical L 2 (-4) 0) := by
  dsimp only
  obtain ⟨a,b,c⟩ := values reference target
  rw [a,b,c]
  cases reference <;> cases target <;> decide

end Seeker.Patch161

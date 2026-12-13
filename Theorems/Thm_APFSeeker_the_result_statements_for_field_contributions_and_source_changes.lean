/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 158
name: APFSeeker_the_result_statements_for_field_contributions_and_source_changes
title: Result in the field contributions and source changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 158, Result158.lean and its original source and build records.
statement: Nonvacuous original trial for the fixed relation and both same-duration native leaves. The native remote make/keeper/reads are also priced on success.
-/
import Definitions.Def_APFSeeker_TheResultForFieldContributionsAndSourceChanges

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.TurnWriter

open Seeker.Dispatch (Room)

open Seeker.Trial150 (Complete)

open Seeker.Signal152 (delivered)

open Seeker.Switch158 (relation fullWord)

open Seeker.Clock158 (arrival)

open Seeker.TwoHomes145 (remote)

namespace Seeker.Result158

theorem writerIff (n : Fin 4) (sender secondOnFirst : Bool) :
    runs (writer remote) (arrival secondOnFirst (delivered n sender)) ↔ secondOnFirst = true := by
  cases secondOnFirst with
  | false => exact ⟨fun h => (Clock158.darkWriter n sender h).elim,fun h => Bool.noConfusion h⟩
  | true => exact ⟨fun _ => rfl,fun _ => Numeric158.brightWriter n sender⟩

/-- Even matching only the fixed receiver's diagonal joint on both successful
arrivals is impossible for a single protocol of the actual original world. -/
theorem noSingle (n : Fin 4) :
    ¬ ∃ p : Pr gTwo, ∃ x y : St p.val.1,
      Executes step p.val.2 (delivered n false) x ∧ Executes step p.val.2 (delivered n true) y ∧
      x.1.2 remote remote = (arrival true (delivered n false)).1.2 remote remote ∧
      y.1.2 remote remote = (arrival false (delivered n true)).1.2 remote remote := by
  rintro ⟨p,x,y,left,right,hx,hy⟩
  have fields := Schedule157.sameField _ _
    ((Relay157.sourceField n false).trans (Relay157.sourceField n true).symm) rfl left right
  have observed := hx.symm.trans ((congrArg (fun f : APFPaper6.TwoWaysGrid.JField => f remote remote) fields).trans hy)
  have bright : (arrival true (delivered n false)).1.2 remote remote =
    (⟨0,0,-768,0⟩,⟨768,0,0,0⟩) := Numeric158.brightJoint n false
  rw [bright,Clock158.darkRow] at observed
  exact (by decide : (⟨0,0,-768,0⟩,⟨768,0,0,0⟩) ≠ APFPaper6.TwoWaysGrid.zeroJ) observed

/-- Nonvacuous original trial for the fixed relation and both same-duration
native leaves. The native remote make/keeper/reads are also priced on success. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧ ∃ n : Fin 4,
      (∀ sender : Bool,
        (∀ z, relation routing (delivered n sender) z ↔ z = arrival (routing sender) (delivered n sender)) ∧
        Complete C hr b (fullWord n sender routing sender) (arrival (routing sender) (delivered n sender)) ∧
        (runs (writer remote) (arrival (routing sender) (delivered n sender)) ↔ sender = false)) ∧
      FarSignal152.Receipt C hr b ((fullWord n false routing false).append Receiver153.listen)
        (Relay157.finish (arrival true (delivered n false))) ∧
      (∀ z : Room, ¬ Executes step Receiver153.listen (arrival false (delivered n true)) z) := by
  obtain ⟨original,n,both⟩ := Switch158.named C hc hr b
  refine ⟨original,n,fun sender => ?_,?_,Clock158.noDarkRecord n true⟩
  · refine ⟨fun z => Switch158.functional _ _ z _ (both sender).1,
      (both sender).2 routing,?_⟩
    cases sender with
    | false => exact ⟨fun _ => rfl,fun _ => Numeric158.brightWriter n false⟩
    | true => exact ⟨fun h => (Clock158.darkWriter n true h).elim,fun h => Bool.noConfusion h⟩
  · exact Relay157.register C hr b _ _ ((both false).2 routing)
      (Relay157.homeFresh n false).1 (Numeric158.brightWriter n false)

end Seeker.Result158

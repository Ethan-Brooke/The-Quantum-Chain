import ReceiverKernel
import DarkBranch
import ChannelContact

set_option autoImplicit false
set_option maxRecDepth 40000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.LocalInterleavings
open APFOne.FieldContinuation (terminal)
namespace APFOne.OneCellTrial

/-- The codebank rail parameter is fixed on this actual live aperture on
both routes. Any schedule of one-owner fragments fails to move the packet. -/
theorem candidate (r a : Bool) (m : ReferenceEmitter.Marks) (G : ℝ) (hG : G ∈ Set.Icc (0:ℝ) 1) :
    let k := DarkBranch.third
    let x := (WriterBoundary.arrival r a,RemoteSwitch.empty m)
    k ∈ RemotePartition.apertures ∧
    (ChannelContact.applyAt G k x = some (AddressedExchange.slot k x) ↔ G=0) ∧
    ¬ ∃ w : Word Move both both, Executes localStep w x (AddressedExchange.slot k x) := by
  dsimp only
  let k := DarkBranch.third
  let x : State both := (WriterBoundary.arrival r a,RemoteSwitch.empty m)
  refine ⟨DarkBranch.third_member,ChannelContact.physical_vacancy G hG _ _ rfl (DarkBranch.third_live r a),?_⟩
  rintro ⟨w,go⟩
  have changed := AddressedExchange.action k k x
  rw [if_pos rfl] at changed
  exact (DarkBranch.no_third_load r a (donor := RemoteSwitch.empty m) rfl both)
    ⟨w,_,go,congrArg Prod.snd changed⟩

private theorem reached {g h : Ctx} (w : Word Fr g h) {x : St g} {u : St h}
    (go : Executes step w x u) : terminal w x = u := by
  induction w with
  | nil => exact go
  | cons f tail ih =>
    obtain ⟨_,⟨_,rfl⟩,endRun⟩ := go
    exact ih endRun

/-- A common receiver test that accepts the turned returned packet and rejects
both held controls evaluates the two returned routes to the identical raw
state. A failed word denotes only its formal field image. -/
theorem herald_loses_route {h : Ctx} (a : Bool) (w : Word Fr gTwo h) {u : St h}
    (go : Executes step w (SpatialReceiver.loaded true a) u)
    (held : ∀ r, ¬ ∃ v, Executes step w (GridFollower.terminal r a) v) :
    terminal w (SpatialReceiver.loaded false a) = terminal w (SpatialReceiver.loaded true a) := by
  apply ReceiverKernel.erased_controls
  intro r
  exact DarkBranch.blocked_zero w (x := SpatialReceiver.loaded true a) (y := GridFollower.terminal r a)
    ⟨rfl,rfl⟩ go (held r)

/-- No live witness for moved AND turned is possible on one native receiver word. -/
theorem no_live_conjunction {h : Ctx} (a : Bool) (w : Word Fr gTwo h) {u : St h}
    (go : Executes step w (SpatialReceiver.loaded true a) u)
    (held : ∀ r, ¬ ∃ v, Executes step w (GridFollower.terminal r a) v)
    (other : ¬ ∃ v, Executes step w (SpatialReceiver.loaded false a) v) : BlankDonor.Dark u := by
  have fact := DarkBranch.blocked_zero w (x := SpatialReceiver.loaded true a)
    (y := SpatialReceiver.loaded false a) ⟨rfl,rfl⟩ go other
  rw [herald_loses_route a w go held,reached w go] at fact
  exact fact

/-- If the herald actually runs on both returned routes, no later test
of the two full endpoint states, including any carried task, can differ. -/
theorem positive_merges {h : Ctx} (a : Bool) (w : Word Fr gTwo h) {u v : St h}
    (on : Executes step w (SpatialReceiver.loaded true a) u)
    (other : Executes step w (SpatialReceiver.loaded false a) v)
    (held : ∀ r, ¬ ∃ z, Executes step w (GridFollower.terminal r a) z) : v = u :=
  (reached w other).symm.trans ((herald_loses_route a w on held).trans (reached w on))

end APFOne.OneCellTrial
#print axioms APFOne.OneCellTrial.candidate
#print axioms APFOne.OneCellTrial.herald_loses_route
#print axioms APFOne.OneCellTrial.no_live_conjunction
#print axioms APFOne.OneCellTrial.positive_merges

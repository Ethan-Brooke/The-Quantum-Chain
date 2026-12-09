import PortExchange
import ReferenceEmitter

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)

namespace APFOne.ReferenceNetwork

def shared (r a b : Bool) := PortExchange.swap (GridFollower.terminal r a,ReferenceEmitter.endState b)

theorem emitter_at_port (b : Bool) :
    (ReferenceEmitter.endState b).1.2 SpatialReceiver.port site = SpatialReceiver.reference := by
  rw [ReferenceEmitter.output_field]
  rfl

/-- A staged calculation on two distinguishable grids. The two native legs
execute from their original starts. The single intervening operation is the
specified raw port exchange; physical admission of it is a separate obligation. -/
theorem trial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (r a b : Bool) :
    let s := RouteService.start GeometricService.source
    Executes step (PortService.history a a r) s (GridFollower.terminal r a) ∧
    InClass C gTwo s ⟨gTwo,PortService.history a a r⟩ ∧
    Executes step (ReferenceEmitter.network b) s (ReferenceEmitter.endState b) ∧
    (InClass C gTwo s ⟨gTwo,ReferenceEmitter.network b⟩ ↔ 3 ≤ C) ∧
    (shared r a b).1 = SpatialReceiver.loaded r a ∧
    (shared r a b).2.1.2 SpatialReceiver.port site = zeroJ ∧
    ((∃ y, Executes step SpatialReceiver.word (shared r a b).1 y) ↔ r = true) ∧
    (r = true → Executes step SpatialReceiver.word (shared r a b).1 (SpatialReceiver.after r a) ∧
      step gTwo gTwo SpatialReceiver.readOut (SpatialReceiver.after r a) (SpatialReceiver.after r a) ∧
      ∀ t ∈ (alignTwo C hr site).carried,
        t.val (APFB01.physicalClass (InClass C gTwo) (SpatialReceiver.after r a)) = true) := by
  dsimp only
  obtain ⟨_,_,_,_,_,_,_,_,_,go,_⟩ := PortService.full_service C hc hr a r
  have admitted := (PortService.admitted_iff C hc hr a a r).mpr rfl
  obtain ⟨_,_,emitted,_,room⟩ := ReferenceEmitter.attached C hc hr b
  obtain ⟨signal,empty,_,_⟩ := PortExchange.transferred r a (ReferenceEmitter.endState b) (emitter_at_port b)
  change (shared r a b).1 = _ at signal
  refine ⟨go,admitted,emitted,room,signal,empty,?_,?_⟩
  · rw [signal]
    exact (SpatialReceiver.registered r a).2.2.1
  · rintro rfl
    rw [signal]
    obtain ⟨ran,read⟩ := (SpatialReceiver.registered true a).2.2.2 rfl
    exact ⟨ran,read,SpatialReceiver.task C hr a⟩

/-- In the two-grid execution the donor can emit first, then remain at its
literal raw endpoint during the entire original receiver protocol. -/
theorem parked_reference (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (r a b : Bool) :
    let start := RouteService.start GeometricService.source
    let emit := ReferenceEmitter.network b
    let serve := PortService.history a a r
    let ready := ReferenceEmitter.endState b
    let saved := GridFollower.terminal r a
    (PortExchange.LocalSchedule.right emit .stop).run (start,start) (start,ready) ∧
    (PortExchange.LocalSchedule.left serve .stop).run (start,ready) (saved,ready) ∧
    (PortExchange.LocalSchedule.right emit (.left serve .stop)).run (start,start) (saved,ready) := by
  dsimp only
  have result := trial C hc hr r a b
  have signal := result.1
  have donor := result.2.2.1
  exact ⟨⟨_,donor,rfl⟩,⟨_,signal,rfl⟩,⟨_,donor,_,signal,rfl⟩⟩

/-- The books of two separate serving processes have separate physical addresses. -/
abbrev Address := Sum (Rec gTwo) (Rec gTwo)

noncomputable def known (r a b : Bool) : Finset Address :=
  ((resource gTwo ⟨gTwo,PortService.history a a r⟩) ∪ charge SpatialReceiver.word).disjSum
    (resource gTwo ⟨gTwo,ReferenceEmitter.network b⟩)

theorem known_bill (r a b : Bool) : (known r a b).card = 9 := by
  obtain ⟨setEq,four⟩ := SpatialReceiver.receiver_bill r a
  have five := (ReferenceEmitter.total_bill b).2
  unfold known
  rw [Finset.card_disjSum,setEq]
  change ((insert SpatialReceiver.address (resource gTwo (pKeepTwo site).val)).card : NNReal) = 4 at four
  change ((resource gTwo ⟨gTwo,ReferenceEmitter.network b⟩).card : NNReal) = 5 at five
  have x : (insert SpatialReceiver.address (resource gTwo (pKeepTwo site).val)).card = 4 := by exact_mod_cast four
  have y : (resource gTwo ⟨gTwo,ReferenceEmitter.network b⟩).card = 5 := by exact_mod_cast five
  rw [x,y]

/-- Charge for the successful two-owner history when the coupling records
belong to the tagged ledger. Previously paid keys are counted exactly once. -/
theorem with_interface (r a b : Bool) (coupling : Finset Address) :
    (known r a b ∪ coupling).card = 9 + (coupling \ known r a b).card := by
  classical
  let paid := known r a b
  have eq : paid ∪ coupling = paid ∪ (coupling \ paid) := by
    ext k
    by_cases h : k ∈ paid <;> simp [h]
  change (paid ∪ coupling).card = _
  rw [eq,Finset.card_union_of_disjoint Finset.disjoint_sdiff,show paid.card = 9 from known_bill r a b]

end APFOne.ReferenceNetwork

#print axioms APFOne.ReferenceNetwork.emitter_at_port
#print axioms APFOne.ReferenceNetwork.trial
#print axioms APFOne.ReferenceNetwork.known_bill
#print axioms APFOne.ReferenceNetwork.with_interface

#print axioms APFOne.ReferenceNetwork.parked_reference

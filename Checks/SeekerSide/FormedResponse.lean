import PhysicalRelation
import SingleResponse
import DriveMatchedHistory

set_option autoImplicit false
set_option maxRecDepth 10000
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.OccupiedFlight APFOne.TurnWriter APFOne.ServiceMemory APFOne.RelativeRead
open APFOne.QuarterCriterion APFOne.PaidRelativeTurn APFOne.ReciprocalPair APFOne.GateSymmetry
open APFPaper5.K1.SideAndRing (held)

namespace APFOne.FormedResponse

def actions (a b : Bool) := DriveMatchedWord.schedule (pickGate a) (pickGate b)
def output (s : St gTwo) (a b : Bool) :=
  ServingMotion.finish (DriveMatchedWord.prepare (actions a b) (ServingMotion.finish s))
def coords (t : St gTwo) := outputsAsCoords (secondOf t.2)

private theorem service_coords (t : St gTwo) : coords (ServingMotion.finish t) = coords t := by
  let f : (Inside → Form) → ℝ × ℝ × ℝ × ℝ := fun cells =>
    (signOf (value (cells 13)),signOf (value (cells 17)),0,0)
  change f ((ServingMotion.finish t).2.2) = f (t.2.2)
  exact congrArg f (funext (inside_through_service t))

theorem paid_response (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (a b : Bool) :
    let y := output s a b
    held (GateWord.ring y) ∧ TieOrbit.obtainable y = TieOrbit.gridAssignments p ∧
    (∀ k : Nat, coords (ServingMotion.finish (moved y 0 k)) =
      APFPaper5.K3.coordQuarter^[k] (coords y)) := by
  let y := output s a b
  have same : GateWord.ring y =
      SingleResponse.scheduled (pickGate a) (pickGate b) (two (GateWord.ring s)) :=
    DriveMatchedWord.actual_ring_run _ _ s
  have ready := same.symm ▸ (SingleResponse.one_effective_update (GateWord.ring s) a b).1
  have paidOut : y.1.1 (pairKey p) = true := paid
  have more : held (two (GateWord.ring y)) := by
    have h := with_the_ring_settled_knocks_leave_it_settled 2 (secondOf y.2) ready
    rw [knocks_given_the_cell_read_as_the_archives_knocks] at h
    exact h
  have long := (physical_four_iff_survives C hc p y paidOut).mpr
    ((held_iff_asymmetry_survives _).mp more)
  refine ⟨ready,(TieOrbit.classify C hc p y paidOut).1 long,?_⟩
  intro k
  exact (service_coords _).trans ((congrArg outputsAsCoords
    (APFMark.Wired.the_two_parts_after_knocks_of_both_places 0 k y.2).2).trans
    (with_the_ring_settled_n_knocks_are_n_quarter_turns_of_the_carrier k _ ready))

def formedWord (p : V3) (a b : Bool) : Word Fr gTwo gTwo :=
  (Word.single (writer p)).append (DriveMatchedWord.guarded p (actions a b))

/-- The same fixed history works through each exact raw target on the occupied
grid. It forms the missing pair there, then serves the target before and after the
local responses. The total tariff is still the original full keeper's tariff. -/
theorem from_missing_through_target (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (p : V3)
    (s : St gTwo) (grid : s.1 = (occTwo p).1) (a b : Bool) :
    let start := mate p s
    let y := output s a b
    start.1.1 (pairKey p) = false ∧ Executes step (Word.single (writer p)) start s ∧
    pKeepTwo p ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried ∧
    Executes step (formedWord p a b) start y ∧ InClass C gTwo start ⟨gTwo,formedWord p a b⟩ ∧
    resource gTwo ⟨gTwo,formedWord p a b⟩ = resource gTwo (pKeepTwo p).val ∧
    (∀ k : Nat, ∀ t ∈ (alignTwo C hr p).carried,
      t.val (APFB01.physicalClass (InClass C gTwo)
        (DriveMatchedWord.prepare ((actions a b).take k) (ServingMotion.finish s))) = true) ∧
    TieOrbit.obtainable y = TieOrbit.gridAssignments p ∧
    (∀ k : Nat, coords (ServingMotion.finish (moved y 0 k)) = APFPaper5.K3.coordQuarter^[k] (coords y)) := by
  obtain ⟨absent,paid,forms,_,_,makerBill,_⟩ := OneGateFormation.formation_on_original_grid C hc p s grid
  obtain ⟨joint,runs,_,tariff,prefixes⟩ := DriveMatchedWord.paid_word C hc hr p s paid (actions a b)
  have paidHistory := paid_response C hc p s paid a b
  have exec := (executes_append step (Word.single (writer p)) (DriveMatchedWord.guarded p (actions a b))
      (mate p s) (output s a b)).mpr ⟨s,forms,runs⟩
  have bill : resource gTwo ⟨gTwo,formedWord p a b⟩ = resource gTwo (pKeepTwo p).val := by
    exact (charge_append (Word.single (writer p)) (DriveMatchedWord.guarded p (actions a b))).trans
      ((congrArg (fun r => charge (Word.single (writer p)) ∪ r) tariff).trans
        ((charge_append (Word.single (writer p)) (pKeepTwo p).val.2).symm.trans makerBill))
  exact ⟨absent,forms,joint,exec,⟨⟨_,exec⟩,bill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩,
    bill,prefixes,paidHistory.2⟩

/-- Specialize to the literal named occupant. Its internal marks use Classical.choose
in the original source, so no initial gate pattern is assumed. -/
theorem named_occupant_turn (C : NNReal) (hc : 1 ≤ C) (p : V3) (a b : Bool) :
    let s := occTwo p
    let y := output s a b
    Executes step (Word.single (writer p)) (mate p s) s ∧
    InClass C gTwo (mate p s) ⟨gTwo,formedWord p a b⟩ ∧
    resource gTwo ⟨gTwo,formedWord p a b⟩ = resource gTwo (pKeepTwo p).val ∧
    ∀ k : Nat, coords (ServingMotion.finish (moved y 0 k)) = APFPaper5.K3.coordQuarter^[k] (coords y) := by
  obtain ⟨_,hit,_,_,admit,bill,_,_,rot⟩ := from_missing_through_target C hc
    (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc) p (occTwo p) rfl a b
  exact ⟨hit,admit,bill,rot⟩

#print axioms paid_response
#print axioms from_missing_through_target
#print axioms named_occupant_turn
end APFOne.FormedResponse

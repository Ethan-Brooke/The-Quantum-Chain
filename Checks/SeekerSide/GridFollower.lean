import PortService

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

namespace APFOne.GridFollower

abbrev terminal (r a : Bool) := ServingMotion.finish (RouteService.cut r a)
def makeSide : Fr gTwo gTwo := .grid _ (.mk (0,0) true site true)
def readSide : Fr gTwo gTwo := .grid _ (.rd (0,0) true site true)
def key := TiedGrid.wayRec true (0,0) site true
def address : Rec gTwo := Sum.inl key
def after (r a : Bool) := act makeSide (terminal r a)
def follow : Word Fr gTwo gTwo := .cons makeSide (.cons readSide (.nil _))
def network (r a : Bool) := (PortService.history a a r).append follow

/-- The pre-existing pair record by itself cannot enable the new writer.
Running it on the actual field creates a previously absent way record. -/
theorem consumes_field (r a : Bool) :
    (terminal r a).1.1 key = false ∧ (terminal r a).1.1 (pairKey site) = true ∧
    ¬ runs readSide (terminal r a) ∧
    ¬ runs makeSide (((terminal r a).1.1,fun _ _ => zeroJ),(terminal r a).2) ∧
    step gTwo gTwo makeSide (terminal r a) (after r a) ∧
    (after r a).1.1 key = true ∧ (after r a).1.1 (pairKey site) = true ∧
    step gTwo gTwo readSide (after r a) (after r a) := by
  have ok : runs makeSide (terminal r a) := by
    refine ⟨site,?_⟩
    change ((terminal r a).1.2 site site).1 ≠ (⟨0,0,0,0⟩ : Num4)
    cases r <;> cases a <;> decide +kernel
  have absent : (terminal r a).1.1 key = false := rfl
  have present : (after r a).1.1 key = true := by
    change Function.update (terminal r a).1.1 key true key = true
    exact Function.update_self ..
  have samePair : (after r a).1.1 (pairKey site) = true := by
    change Function.update (terminal r a).1.1 key true (pairKey site) = true
    rw [Function.update_of_ne (show pairKey site ≠ key by decide +kernel)]
    rfl
  refine ⟨absent,rfl,?_,?_,⟨ok,rfl⟩,present,samePair,⟨present,rfl⟩⟩
  · intro yes
    exact Bool.false_ne_true (absent.symm.trans yes)
  · rintro ⟨q,hq⟩
    exact hq rfl

theorem new_address : address ∉ resource gTwo (pKeepTwo site).val := by
  rw [ServingMotion.original_records]
  intro h
  rcases Finset.mem_union.mp h with grid | marks
  · obtain ⟨_,hm,e⟩ := Finset.mem_map.mp grid
    obtain rfl := Finset.mem_singleton.mp hm
    cases e
  · obtain ⟨_,_,e⟩ := Finset.mem_map.mp marks
    cases e

theorem follow_charge : charge follow = {address} := by
  change ({key} : Finset _).map (inlE gTwo) ∪ (({key} : Finset _).map (inlE gTwo) ∪ ∅) = _
  simp [address,inlE]

theorem total_bill (r a : Bool) :
    resource gTwo ⟨gTwo,network r a⟩ = insert address (resource gTwo (pKeepTwo site).val) ∧
    calibration gTwo (resource gTwo ⟨gTwo,network r a⟩) = 4 := by
  have base : charge (PortService.history a a r) = resource gTwo (pKeepTwo site).val :=
    PortService.billed a a r
  have setEq : resource gTwo ⟨gTwo,network r a⟩ = insert address (resource gTwo (pKeepTwo site).val) := by
    change charge ((PortService.history a a r).append follow) = _
    rw [charge_append,base,follow_charge,Finset.union_comm]
    simp
  refine ⟨setEq,?_⟩
  rw [setEq]
  have baseCost := ServingMotion.exact_bill site
  unfold calibration at baseCost ⊢
  rw [Finset.card_insert_of_notMem new_address,Nat.cast_add,Nat.cast_one,baseCost]
  norm_num

/-- The join occurs after the complete original service at its named finish.
All original carried tests stay true even as a further grid record is made. -/
theorem attached (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (r a : Bool) :
    let start := RouteService.start GeometricService.source
    Executes step (PortService.history a a r) start (terminal r a) ∧
    Executes step follow (terminal r a) (after r a) ∧
    Executes step (network r a) start (after r a) ∧
    (∀ task ∈ (alignTwo C hr site).carried,
      task.val (APFB01.physicalClass (InClass C gTwo) (after r a)) = true) ∧
    (InClass C gTwo start ⟨gTwo,network r a⟩ ↔ 2 ≤ C) := by
  dsimp only
  have original := (PortService.full_service C hc hr a r).2.2.2.2.2.2.2.2.2.1
  have h := consumes_field r a
  obtain ⟨_,_,_,_,write,_,still,read⟩ := h
  have suffixRun : Executes step follow (terminal r a) (after r a) :=
    ⟨_,write,_,read,rfl⟩
  have run := (executes_append step _ _ _ _).mpr ⟨terminal r a,original,suffixRun⟩
  have tasks := FamilyRepair.established C hr site (act makeSide (RouteService.cut r a)) still
  refine ⟨original,suffixRun,run,tasks,?_⟩
  have budgetForm : cap C gTwo = C + 2 := rfl
  constructor
  · intro admitted
    have room := admitted.2
    rw [(total_bill r a).2,budgetForm] at room
    exact le_of_add_le_add_right (show (2 : NNReal) + 2 ≤ C + 2 from (by norm_num : (2 : NNReal) + 2 = 4) ▸ room)
  · intro room
    refine ⟨⟨_,run⟩,?_⟩
    rw [(total_bill r a).2,budgetForm]
    calc (4 : NNReal) = 2 + 2 := by norm_num
         _ ≤ C + 2 := add_le_add room le_rfl

end APFOne.GridFollower
#print axioms APFOne.GridFollower.consumes_field
#print axioms APFOne.GridFollower.total_bill
#print axioms APFOne.GridFollower.attached

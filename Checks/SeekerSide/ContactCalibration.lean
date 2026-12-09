import DonorCalibration
import ReferenceNetwork
import TwistedExchange
import ReceiverLinks

set_option autoImplicit false
set_option maxRecDepth 20000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)

namespace APFOne.ContactCalibration

abbrev Gain := TwistedExchange.Gain
def twist (j : Fin 4) := ReceiverLinks.unit (j.val : ZMod 4)
def effective (j n : Fin 4) := TwistedExchange.mul (twist j) (DonorCalibration.gain n)

theorem all_unit_gains (k : Gain) (h : TwistedExchange.unit k) :
    ∃ j : Fin 4, twist j = k := by
  obtain ⟨n,hn⟩ := DonorCalibration.covers_units k h
  have id : twist (-n) = DonorCalibration.gain n := by fin_cases n <;> rfl
  exact ⟨-n,id.trans hn⟩

def joined (j n : Fin 4) (r a b : Bool) : St gTwo :=
  (TwistedExchange.exchange (twist j) (GridFollower.terminal r a,DonorCalibration.calibrated b n)).1

theorem at_receiver (j n : Fin 4) (r a b : Bool) :
    joined j n r a b = PhaseLock.incoming r a (1,0) (effective j n) := by
  rw [← TwistedExchange.actual_ports (effective j n) r a b]
  apply congrArg (PortExchange.replacePort (GridFollower.terminal r a))
  have original : TwistedExchange.atPort (ReferenceEmitter.endState b) = SpatialReceiver.reference := by
    unfold TwistedExchange.atPort
    rw [ReferenceEmitter.output_field]
    rfl
  change CornerScalar.joint (twist j) (TwistedExchange.atPort (DonorCalibration.calibrated b n)) =
    CornerScalar.joint (effective j n) (TwistedExchange.atPort (ReferenceEmitter.endState b))
  rw [original]
  have port : TwistedExchange.atPort (DonorCalibration.calibrated b n) =
      CornerScalar.joint (DonorCalibration.gain n) SpatialReceiver.reference := DonorCalibration.port_value b n
  rw [port]
  fin_cases j <;> fin_cases n <;> rfl

/-- Genuine execution of the native fresh writer and read, on its named
endpoint. Each setting is a separate preparation of the same signal route. -/
def freshRead (j n : Fin 4) (r a b : Bool) : Prop :=
  let t := PhaseLock.arrived r a (1,0) (effective j n)
  let y := act SpatialReceiver.make t
  Executes step SpatialReceiver.word (joined j n r a b) y ∧ t.1.1 SpatialReceiver.key = false ∧
    y.1.1 SpatialReceiver.key = true ∧ step gTwo gTwo SpatialReceiver.readOut y y

theorem read_pattern (j n : Fin 4) (r a b : Bool) :
    freshRead j n r a b ↔ r = true ∨ j ≠ n := by
  unfold freshRead
  dsimp only
  rw [at_receiver]
  obtain ⟨word,blank,record⟩ := PhaseLock.actual_read_iff r a (1,0) (effective j n)
  have algebra : PhaseLock.row r (1,0) (effective j n) ≠ PhaseLock.empty ↔ r = true ∨ j ≠ n := by
    have eq : effective j n = (1,0) ↔ j = n := by fin_cases j <;> fin_cases n <;> decide +kernel
    cases r with
    | false => simp only [Bool.false_eq_true,false_or,ne_eq,(PhaseLock.calibrated _).1,eq]
    | true => exact iff_of_true (PhaseLock.calibrated _).2 (Or.inl rfl)
  exact ⟨fun h => algebra.mp (word.mp h.1),fun h => ⟨word.mpr (algebra.mpr h),blank,record (algebra.mpr h)⟩⟩

theorem tuned (j n : Fin 4) (a b : Bool) :
    (∀ r, freshRead j n r a b ↔ r = true) ↔ j = n := by
  constructor
  · intro h
    by_contra ne
    exact Bool.false_ne_true ((h false).mp ((read_pattern j n false a b).mpr (Or.inr ne)))
  · rintro rfl r
    simp [read_pattern]

/-- No calibration value needs to be known to compare these FOUR separate
native settings, provided the coupling keeps the same unknown twist. -/
theorem all_settings (j : Fin 4) (r a b : Bool) :
    (∀ n, freshRead j n r a b) ↔ r = true := by
  constructor
  · intro h
    simpa using (read_pattern j j r a b).mp (h j)
  · intro h n
    exact (read_pattern j n r a b).mpr (Or.inl h)

/-- Every preset list that guarantees a blocked reference trial against
all four possible fixed twists contains all four settings. -/
theorem all_four_needed (settings : Finset (Fin 4)) (a b : Bool) :
    (∀ j, ∃ n ∈ settings, ¬ freshRead j n false a b) ↔ settings = Finset.univ := by
  constructor
  · intro covers
    apply Finset.eq_univ_of_forall
    intro j
    obtain ⟨n,mem,dark⟩ := covers j
    have h : j = n := by
      by_contra ne
      exact dark ((read_pattern j n false a b).mpr (Or.inr ne))
    simpa only [h] using mem
  · rintro rfl j
    exact ⟨j,Finset.mem_univ j,fun lit => by simpa using (read_pattern j j false a b).mp lit⟩

/-- Trial-dependent drift can hide the cancellation on every unturned run. -/
theorem drift_can_hide (a b : Bool) : ∃ offset : Fin 4 → Fin 4, ∀ n, freshRead (offset n) n false a b := by
  refine ⟨fun n => n+1,fun n => (read_pattern _ _ _ _ _).mpr (Or.inr ?_)⟩
  fin_cases n <;> decide

/-- The chosen compensator recovers the literal, previously verified receiver
input, not just its dark/bright pattern. -/
theorem corrected_input (j : Fin 4) (r a b : Bool) :
    joined j j r a b = SpatialReceiver.loaded r a := by
  rw [at_receiver]
  have one : effective j j = (1,0) := by fin_cases j <;> rfl
  rw [one,← TwistedExchange.actual_ports (1,0) r a b]
  unfold TwistedExchange.received
  rw [TwistedExchange.straight,JointObservation.loaded]

/-- Each prepared trial can use the original signal service, the adjusted
donor's original full service and the original native read. Charge for the
candidate interaction itself remains an independent physical obligation. -/
theorem known_addresses (r a b : Bool) (n : Nat) :
    ((resource gTwo ⟨gTwo,PortService.history a a r⟩ ∪ charge SpatialReceiver.word).disjSum
      (resource gTwo ⟨gTwo,DonorCalibration.whole b n⟩)) = ReferenceNetwork.known r a b ∧
    (ReferenceNetwork.known r a b).card = 9 := by
  rw [(DonorCalibration.whole_bill b n).1]
  exact ⟨rfl,ReferenceNetwork.known_bill r a b⟩

theorem corrected_task (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (j : Fin 4) (a b : Bool) :
    let s := RouteService.start GeometricService.source
    Executes step (PortService.history a a true) s (GridFollower.terminal true a) ∧
    Executes step (DonorCalibration.whole b j.val) s (DonorCalibration.calibrated b (DonorCalibration.index j.val)) ∧
    Executes step SpatialReceiver.word (joined j j true a b) (SpatialReceiver.after true a) ∧
    (∀ t ∈ (alignTwo C hr site).carried,
      t.val (APFB01.physicalClass (InClass C gTwo) (SpatialReceiver.after true a)) = true) := by
  dsimp only
  rw [corrected_input]
  exact ⟨(ReferenceNetwork.trial C hc hr true a b).1,
    (DonorCalibration.full_service C hc hr b j.val).1,
    ((SpatialReceiver.registered true a).2.2.2 rfl).1,SpatialReceiver.task C hr a⟩

/-- After the linked spatial update, the remainder is the original native
two-fragment writer/read. No cost or admission for a cross-grid link is posited. -/
theorem linked_record (L : V3 → ZMod 4) (r a : Bool) :
    let t := ReceiverLinks.arrival L r a
    let y := act SpatialReceiver.make t
    t.1.1 SpatialReceiver.key = false ∧
    ((∃ z, Executes step SpatialReceiver.detect t z) ↔ r = true ∨ L site + L ReceiverLinks.mid ≠ 0) ∧
    (r = true ∨ L site + L ReceiverLinks.mid ≠ 0 →
      Executes step SpatialReceiver.detect t y ∧ y.1.1 SpatialReceiver.key = true ∧
      step gTwo gTwo SpatialReceiver.readOut y y) := by
  dsimp only
  let t := ReceiverLinks.arrival L r a
  have key : (act SpatialReceiver.make t).1.1 SpatialReceiver.key = true := by
    change Function.update t.1.1 SpatialReceiver.key true SpatialReceiver.key = true
    exact Function.update_self ..
  have yes (h : r = true ∨ L site + L ReceiverLinks.mid ≠ 0) :
      Executes step SpatialReceiver.detect t (act SpatialReceiver.make t) :=
    ⟨_,⟨(ReceiverLinks.signed_edges L r a).mpr h,rfl⟩,_,⟨key,rfl⟩,rfl⟩
  refine ⟨rfl,⟨?_,fun h => ⟨_,yes h⟩⟩,fun h => ⟨yes h,key,key,rfl⟩⟩
  rintro ⟨_,_,⟨enabled,_⟩,_⟩
  exact (ReceiverLinks.signed_edges L r a).mp enabled

end APFOne.ContactCalibration
#print axioms APFOne.ContactCalibration.all_unit_gains
#print axioms APFOne.ContactCalibration.at_receiver
#print axioms APFOne.ContactCalibration.read_pattern
#print axioms APFOne.ContactCalibration.tuned
#print axioms APFOne.ContactCalibration.all_settings
#print axioms APFOne.ContactCalibration.all_four_needed
#print axioms APFOne.ContactCalibration.drift_can_hide

#print axioms APFOne.ContactCalibration.corrected_input
#print axioms APFOne.ContactCalibration.known_addresses
#print axioms APFOne.ContactCalibration.corrected_task

#print axioms APFOne.ContactCalibration.linked_record

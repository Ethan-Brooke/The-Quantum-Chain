import NativePortTurn
import ContactCalibration

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)

namespace APFOne.ServedTransfer

def trial (r a b : Bool) (n : Fin 4) : PortExchange.PairState :=
  (GridFollower.terminal r a, DonorCalibration.calibrated b n)

def result (x : PortExchange.PairState) : PortExchange.PairState :=
  NativePortTurn.decode (NativePortTurn.shell x)
    (NativePortTurn.carrier (NativePortTurn.oriented (NativePortTurn.sockets x))).1.2

/-- Equality on both full owners after decoding for every native donor setting.
    The run inside the carrier is separately certified by NativePortTurn.run. -/
theorem result_eq (r a b : Bool) (n : Fin 4) :
    result (trial r a b n) = PortExchange.swap (trial r a b n) := by
  let x := trial r a b n
  change NativePortTurn.decode (NativePortTurn.shell x)
    (NativePortTurn.pack (NativePortTurn.oriented (NativePortTurn.sockets x))) = PortExchange.swap x
  rw [← NativePortTurn.packed_turn,NativePortTurn.decoded_action]
  have empty := (SpatialReceiver.only_reference_changes r a).2.1
  change (_,PortExchange.replacePort _ (NativePortTurn.neg ((GridFollower.terminal r a).1.2 SpatialReceiver.port site))) =
    (_,PortExchange.replacePort _ ((GridFollower.terminal r a).1.2 SpatialReceiver.port site))
  rw [empty]; rfl

theorem original_receiver (r a b : Bool) (n : Fin 4) :
    (result (trial r a b n)).1 = ContactCalibration.joined 0 n r a b := by
  rw [result_eq]
  exact (congrArg Prod.fst (TwistedExchange.straight (trial r a b n))).symm

/-- Source runs, a real carrier run, the decoded named receiver run and the
    carried task at the successful endpoint. This lists the runs on their
    respective domains; it supplies no physical encoder or return wire. -/
theorem served (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (a b : Bool) :
    let start := RouteService.start GeometricService.source
    let x := trial true a b 0
    let v := NativePortTurn.sockets x
    Executes step (PortService.history a a true) start x.1 ∧
    Executes step (DonorCalibration.whole b 0) start x.2 ∧
    Executes step NativePortTurn.word (NativePortTurn.carrier v) (NativePortTurn.carrier (NativePortTurn.oriented v)) ∧
    Executes step SpatialReceiver.word (result x).1 (SpatialReceiver.after true a) ∧
    (∀ t ∈ (alignTwo C hr site).carried,
      t.val (APFB01.physicalClass (InClass C gTwo) (SpatialReceiver.after true a)) = true) := by
  dsimp only
  obtain ⟨first,second,last,tasks⟩ := ContactCalibration.corrected_task C hc hr (0 : Fin 4) a b
  rw [original_receiver]
  exact ⟨first,second,NativePortTurn.run _,last,tasks⟩

/-- Three independent books in this accounting convention. An encoder or
    return path can have additional costs. No physical identification of keys
    is made across the three apparatuses. -/
theorem separate_carrier_bill (r a b : Bool) :
    ((ReferenceNetwork.known r a b).disjSum (charge NativePortTurn.word)).card = 11 := by
  rw [Finset.card_disjSum,ReferenceNetwork.known_bill,NativePortTurn.price,NativePortTurn.address_count]

end APFOne.ServedTransfer
#print axioms APFOne.ServedTransfer.result_eq
#print axioms APFOne.ServedTransfer.original_receiver
#print axioms APFOne.ServedTransfer.served
#print axioms APFOne.ServedTransfer.separate_carrier_bill

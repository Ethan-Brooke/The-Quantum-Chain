import CodedReceiver
import SpatialTransport
import RelativePortPhase
import WriterBoundary

set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site lap)
namespace APFOne.CommonSourceRun

def wing (n : Fin 4) : V3 :=
  ![⟨4,4,2⟩,⟨-4,4,-2⟩,⟨4,4,-2⟩,⟨-4,4,2⟩] n
def facing (n : Fin 4) (j : TwoWays.Joint2) : TwoWays.Joint2 :=
  if n = 1 ∨ n = 3 then (j.2,j.1) else j
def fourLaps (F : JField) := lap (lap (lap (lap F)))
def pulse := onlyAtJ site site TwoWays.singlet
def unitWing : TwoWays.Joint2 := (⟨1,0,0,1⟩,⟨0,0,0,0⟩)

/- Prior source check. Paper 1 Supplement v9.28 requires the original complete
process and joint bill. Paper 5 Supplement v7.33 distinguishes same-trial
recombination from independently prepared carriers. The parked FP4 process
defender separates common history from nonclassicality. GeometricService and
ReferenceEmitter supply the shared literal prefix. WriterBoundary and
SpatialTransport give the effect of localized captures. This file evaluates a
record-free flight after the original B06 service. -/

/-- Coordinates for a unit singlet. The first-way row is named by the sign
of the outgoing heading. The four phases are read off the same field. -/
theorem tap_table :
  fourLaps pulse site site = CornerScalar.joint (4,0) TwoWays.singlet ∧
  fourLaps pulse SpatialReceiver.port site = zeroJ ∧
  (∀ n, facing n (fourLaps pulse (wing n) site) =
    CornerScalar.joint (DonorCalibration.gain n) (CornerScalar.joint (4,0) unitWing)) ∧
  fourLaps pulse ⟨4,4,4⟩ site = CornerScalar.joint (0,-1) unitWing := by
  exact ⟨rfl,rfl,by intro n; fin_cases n <;> rfl,rfl⟩

/-- A lap uses the existing three heading ticks, costs no address, and does
not act on the book or either modulator. -/
def lapse (x : St gTwo) : St gTwo := ((x.1.1,lap x.1.2),x.2)
def flight := TicksBeforePair.ticks.append
  (TicksBeforePair.ticks.append (TicksBeforePair.ticks.append TicksBeforePair.ticks))
def after (r a : Bool) := lapse (lapse (lapse (lapse (GridFollower.terminal r a))))
def history (r a : Bool) := (PortService.history a a r).append flight

private theorem lap_run (x : St gTwo) : Executes step TicksBeforePair.ticks x (lapse x) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
theorem flight_run (x : St gTwo) : Executes step flight x (lapse (lapse (lapse (lapse x)))) := by
  apply (executes_append step _ _ _ _).mpr
  refine ⟨_,lap_run x,?_⟩
  apply (executes_append step _ _ _ _).mpr
  refine ⟨_,lap_run _,?_⟩
  exact (executes_append step _ _ _ _).mpr ⟨_,lap_run _,lap_run _⟩

private theorem lap_linear (k : ℤ × ℤ) (F : JField) :
    lap (CornerScalar.field k F) = CornerScalar.field k (lap F) := by
  unfold TicksBeforePair.lap
  rw [(CornerScalar.tick k 1 F).1,(CornerScalar.tick k 2 _).1,(CornerScalar.tick k 0 _).1]

private theorem from_unit (r a : Bool) :
    (after r a).1.2 = CornerScalar.field (LoadedResult.scale r) (fourLaps pulse) := by
  change fourLaps (CornerScalar.field (LoadedResult.scale r) pulse) = _
  unfold fourLaps
  rw [lap_linear,lap_linear,lap_linear,lap_linear]

def emitted (r : Bool) := CornerScalar.joint (LoadedResult.scale r) unitWing

/-- All four independently indexed readings of a single field. No other
preparation is supplied. The old empty port remains empty. -/
theorem same_trial (r a : Bool) :
    (after r a).1.2 site site = CornerScalar.joint (4,0) (SpatialReceiver.signal r) ∧
    (after r a).1.2 SpatialReceiver.port site = zeroJ ∧
    (∀ n, facing n ((after r a).1.2 (wing n) site) =
      CornerScalar.joint (4,0) (CornerScalar.joint (DonorCalibration.gain n) (emitted r))) ∧
    (after r a).1.2 ⟨4,4,4⟩ site = CornerScalar.joint (0,-1) (emitted r) := by
  rw [from_unit]
  simp only [CornerScalar.field,tap_table.1,tap_table.2.1,tap_table.2.2.2]
  refine ⟨by cases r <;> rfl,by cases r <;> rfl,?_,by cases r <;> rfl⟩
  intro n
  have switch (k : ℤ × ℤ) (j : TwoWays.Joint2) : facing n (CornerScalar.joint k j) =
      CornerScalar.joint k (facing n j) := by unfold facing; split <;> rfl
  rw [switch,tap_table.2.2.1]
  cases r <;> fin_cases n <;> rfl

/-- The reference on the unturned history is exactly the previously emitted
reference. Both signal routes also work, with their respective native source
gain retained on every live component. -/
theorem actual_packets (a : Bool) (n : Fin 4) :
    (after false a).1.2 site site = CornerScalar.joint (4,0) (SpatialReceiver.signal false) ∧
    (after false a).1.2 SpatialReceiver.port site = zeroJ ∧
    facing n ((after false a).1.2 (wing n) site) = CornerScalar.joint (4,0) (DonorCalibration.packet n) :=
  ⟨(same_trial false a).1,(same_trial false a).2.1,(same_trial false a).2.2.1 n⟩

theorem original_history (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (r a : Bool) :
    Executes step (history r a) (RouteService.start GeometricService.source) (after r a) ∧
    InClass C gTwo (RouteService.start GeometricService.source) ⟨gTwo,history r a⟩ ∧
    (after r a).1.1 = (GridFollower.terminal r a).1.1 ∧ (after r a).2 = (GridFollower.terminal r a).2 ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) (after r a)) = true) ∧
    resource gTwo ⟨gTwo,history r a⟩ = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,history r a⟩) = 3 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,old,room,oldBill,oldPrice⟩ := PortService.full_service C hc hr a r
  have run := (executes_append step _ _ _ _).mpr ⟨_,old,flight_run (GridFollower.terminal r a)⟩
  have free : charge flight = ∅ := by simp [flight,charge_append,TicksBeforePair.free]
  have bill : resource gTwo ⟨gTwo,history r a⟩ = resource gTwo ⟨gTwo,PortService.history a a r⟩ := by
    change charge ((PortService.history a a r).append flight) = _
    rw [charge_append,free,Finset.union_empty]
    rfl
  let raw : St gTwo := ((after r a).1,(LoadedResult.ctrl a).2)
  have paid : raw.1.1 (pairKey site) = true := rfl
  exact ⟨run,⟨⟨_,run⟩,bill ▸ room.2⟩,rfl,rfl,FamilyRepair.established C hr site raw paid,
    bill.trans oldBill,bill ▸ oldPrice⟩

/-- Serving the original unturned task is the entire common prefix. Continuing
that very endpoint with the old emitter gives each calibrated donor separately. -/
theorem shared_served_prefix (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (a : Bool) (n : Fin 4) :
    Executes step (PortService.history a a false) (RouteService.start GeometricService.source)
      (GridFollower.terminal false a) ∧
    Executes step flight (GridFollower.terminal false a) (after false a) ∧
    Executes step (ReferenceEmitter.word.append (DonorCalibration.repeats n.val))
      (GridFollower.terminal false a) (DonorCalibration.calibrated a n) :=
  ⟨(ReferenceEmitter.attached C hc hr a).1,flight_run _,(executes_append step _ _ _ _).mpr
    ⟨_,ReferenceEmitter.deliver a,DonorCalibration.run_index a n⟩⟩

/-- Arbitrary prior raw fields have the same limitation: the last pair
writer in the complete serving word discards every off-site reference. -/
theorem receiver_alone (a r : Bool) {x y : St gTwo}
    (go : Executes step (PortService.history a a r) x y) :
    y.1.2 SpatialReceiver.port site = zeroJ := by
  obtain ⟨_,_,g⟩ := (executes_append step _ _ _ _).mp go
  obtain ⟨_,_,g⟩ := (executes_append step _ _ _ _).mp g
  obtain ⟨_,_,g⟩ := (executes_append step _ _ _ _).mp g
  obtain ⟨c,hw,hk⟩ := g
  rw [(ServingMotion.executes_iff site c y).mp hk |>.2]
  change c.1.2 SpatialReceiver.port site = zeroJ
  rw [(WriterBoundary.writer_rule site _ _).mp hw |>.2]
  rfl

private theorem last_cut {p : V3} {s : Bool} {x y : St gTwo}
    (run : Executes step (ReferenceEmitter.chunk p s) x y) (t q : V3) (h : t ≠ p) :
    y.1.2 t q = zeroJ := by
  obtain ⟨_,_,z,write,rest⟩ := (executes_append step _ _ _ _).mp run
  change z = y at rest
  subst y
  exact SpatialTransport.outside_final_cut p s _ _ write t q h

theorem donor_alone (b : Bool) (n : Nat) {x y : St gTwo}
    (go : Executes step (DonorCalibration.whole b n) x y) : y.1.2 site site = zeroJ := by
  obtain ⟨z,net,reps⟩ := (executes_append step _ _ _ _).mp go
  cases n with
  | zero =>
    change z = y at reps
    subst y
    obtain ⟨_,_,w⟩ := (executes_append step _ _ _ _).mp net
    obtain ⟨_,_,w⟩ := (executes_append step _ _ _ _).mp w
    obtain ⟨_,_,w⟩ := (executes_append step _ _ _ _).mp w
    obtain ⟨_,_,w⟩ := (executes_append step _ _ _ _).mp w
    exact last_cut w site site (by decide +kernel)
  | succ m =>
    obtain ⟨_,_,w⟩ := (executes_append step _ _ _ _).mp reps
    obtain ⟨_,_,w⟩ := (executes_append step _ _ _ _).mp w
    exact last_cut w site site (by decide +kernel)

/-- On a single grid, either serial ordering of the two complete original
histories ends with one required socket empty, for every donor phase. -/
theorem serial_exclusion (r a b : Bool) (n : Fin 4) (x y : St gTwo)
    (both : y.1.2 site site ≠ zeroJ ∧ y.1.2 SpatialReceiver.port site ≠ zeroJ) :
    ¬ Executes step ((PortService.history a a r).append (DonorCalibration.whole b n.val)) x y ∧
    ¬ Executes step ((DonorCalibration.whole b n.val).append (PortService.history a a r)) x y := by
  constructor
  · intro go
    obtain ⟨_,_,tail⟩ := (executes_append step _ _ _ _).mp go
    exact both.1 (donor_alone b n.val tail)
  · intro go
    obtain ⟨_,_,tail⟩ := (executes_append step _ _ _ _).mp go
    exact both.2 (receiver_alone a r tail)

end APFOne.CommonSourceRun
#print axioms APFOne.CommonSourceRun.tap_table
#print axioms APFOne.CommonSourceRun.same_trial
#print axioms APFOne.CommonSourceRun.actual_packets
#print axioms APFOne.CommonSourceRun.original_history
#print axioms APFOne.CommonSourceRun.shared_served_prefix
#print axioms APFOne.CommonSourceRun.receiver_alone
#print axioms APFOne.CommonSourceRun.donor_alone
#print axioms APFOne.CommonSourceRun.serial_exclusion

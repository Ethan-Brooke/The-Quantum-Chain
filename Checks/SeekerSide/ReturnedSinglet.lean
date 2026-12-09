import FlightArrival
import AxisSupport

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6 APFPaper6.TwoWaysGrid
open APFPaper1.RecordOccupant APFB06.ByTheTie
open APFOne.OccupiedFlight APFOne.RecordedArrival APFOne.TurnWriter APFOne.RemoteRepair APFOne.ByTheTie

namespace APFOne.ReturnedSinglet

def home : V3 := ⟨0,0,0⟩
def remote : V3 := ⟨0,0,2⟩
def seed : JField := onlyAtJ home home (gainPair false TwoWays.singlet)
def advance (k : Fin 3) (F : JField) := tickSecond k (tickFirst k F)
def lap (F : JField) := advance 0 (advance 2 (advance 1 F))
def result : JField := lap (lap seed)

private theorem lap_flight {F : JField} (h : Flight home (0,0) F) : Flight home (0,0) (lap F) :=
  .second (.first (.second (.first (.second (.first h)))))

theorem result_is_generated : Flight home (0,0) result :=
  lap_flight (lap_flight (.meeting TwoWays.singlet
    at_the_tie_only_the_side_opposed_can_be_gained_and_each_way_can_gain_either_side.2.1))

def homeJoint : TwoWays.Joint2 := (⟨0,0,-16,0⟩,⟨16,0,0,0⟩)
def remoteJoint : TwoWays.Joint2 := (⟨0,0,4,0⟩,⟨-4,0,0,0⟩)

set_option maxHeartbeats 4000000 in
theorem values : result home home = homeJoint ∧ result remote remote = remoteJoint := by
  exact ⟨rfl,rfl⟩

private theorem home_relation :
    foundInTurn homeJoint = foundInTurn TwoWays.singlet := by
  funext u x
  apply propext
  cases first : x 0 <;> cases second : x 1 <;>
    simp [foundInTurn,first,second,homeJoint,TwoWays.singlet,TwoWays.firstOpen,
      TwoWays.secondOpen,TwoWays.gainFirst,MarkWorld.SideOpen]

/-- The returned local test reads precisely the original opposed pair. -/
theorem holds_at_home :
    WhollyJointByTheTie sideOfWay (foundInTurn (result home home)) theTie Finset.univ (differ sideOfWay 0 1) := by
  rw [values.1,home_relation,← the_joint_at_the_tie_is_the_antisymmetric_joint home]
  exact what_can_be_found_in_turn_from_the_tie_is_wholly_joint_by_the_tie home

theorem two_separated_record_probes_on_a_formed_carrier (C : NNReal) (hC : 1 ≤ C) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC
    let a := Retarget.alignment C hr home result
    let x := Retarget.stateAt home result
    Retarget.Proposed C hr {⟨gTwo,a⟩} ∧
    pKeepTwo home ∈ Retarget.joints C hr gTwo a.carried ∧
    APFB01.physicalClass (InClass C gTwo) x = a.carrier ∧
    InClass C gTwo x (pKeepTwo home).val ∧
    calibration gTwo (resource gTwo (pKeepTwo home).val) = 3 ∧
    InClass C gTwo x (probe home) ∧ InClass C gTwo x (probe remote) ∧ paidArrival C home x := by
  intro hr a x
  obtain ⟨typed,joint,served,exec,price⟩ := Retarget.field_transfer_from_pass223 C hC home result
  refine ⟨typed,joint,rfl,served,price,(probe_iff C hC home _).2 ?_,(probe_iff C hC remote _).2 ?_,
    (paid_arrival_iff_flight C hC home x).2 ⟨x,rfl,((ServingMotion.executes_iff home x _).mp exec).1,result_is_generated⟩⟩
  · change pairOpen false (result home home)
    rw [values.1]
    simp [pairOpen,gainPair,homeJoint,zeroJ]
  · change pairOpen false (result remote remote)
    rw [values.2]
    simp [pairOpen,gainPair,remoteJoint,zeroJ]

/-- Three successive advances on the original cyclic headings, in the original context. -/
def lapWord : Word Fr gTwo gTwo :=
  .cons (.grid _ (.tick1 (0,0))) (.cons (.grid _ (.tick2 (1,0)))
  (.cons (.grid _ (.tick1 (1,1))) (.cons (.grid _ (.tick2 (2,1)))
  (.cons (.grid _ (.tick1 (2,2))) (.cons (.grid _ (.tick2 (0,2))) (.nil _))))))

private theorem run_lap (book : TiedGrid.Rc → Bool) (F : JField) (m : APFMark.Words.St gTwo.2) :
    Executes step lapWord ((book,F),m) ((book,lap F),m) := by
  exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
    _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

private theorem lap_free : charge lapWord = ∅ := by
  simp [charge,lapWord,keptByFragments,keptFrag,TiedGrid.kf]

def route : Word Fr gTwo gTwo :=
  ((Word.single (writer home)).append lapWord).append lapWord

/-- This identified original word starts at the named missing mate, performs the
original writer, moves the two ways twice around the headings, and preserves the
entire account when the full service runs at its new occupant. -/
theorem named_route (C : NNReal) (hC : 1 ≤ C) :
    let z := mate home (occTwo home)
    let t := Retarget.stateAt home result
    z.1.1 (pairKey home) = false ∧ Executes step route z t ∧
    Executes step (pKeepTwo home).val.2 t (ServingMotion.finish t) ∧
    InClass C gTwo z ⟨gTwo,route.append (pKeepTwo home).val.2⟩ ∧
    resource gTwo ⟨gTwo,route.append (pKeepTwo home).val.2⟩ = resource gTwo (pKeepTwo home).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,route.append (pKeepTwo home).val.2⟩) = 3 := by
  intro z t
  obtain ⟨created,_,_,samePrice,price⟩ := named_repair_by_member_reversal home C hC
  have create_lap : Executes step ((Word.single (writer home)).append lapWord) z
      (Retarget.stateAt home (lap seed)) :=
    (executes_append step _ _ _ _).2 ⟨occTwo home,created,run_lap _ _ _⟩
  have execute : Executes step route z t :=
    (executes_append step _ _ _ _).2 ⟨_,create_lap,run_lap _ _ _⟩
  obtain ⟨_,_,admit,serve,_⟩ := Retarget.field_transfer_from_pass223 C hC home result
  have cost : resource gTwo ⟨gTwo,route.append (pKeepTwo home).val.2⟩ =
      resource gTwo ⟨gTwo,writeServe home⟩ := by
    change charge (route.append _) = charge ((Word.single (writer home)).append (pKeepTwo home).val.2)
    have h : charge route = charge (Word.single (writer home)) := calc
      _ = charge ((Word.single (writer home)).append lapWord) ∪ charge lapWord := charge_append _ _
      _ = _ := by rw [charge_append (Word.single (writer home)) lapWord,lap_free]; simp
    calc
      _ = charge route ∪ charge (pKeepTwo home).val.2 := charge_append route _
      _ = charge (Word.single (writer home)) ∪ charge (pKeepTwo home).val.2 := by rw [h]
      _ = _ := (charge_append (Word.single (writer home)) _).symm
  have absent : z.1.1 (pairKey home) = false := by
    change Function.update (occTwo home).1.1 (pairKey home) false (pairKey home) = false
    exact Function.update_self ..
  refine ⟨absent,execute,serve,⟨⟨_,(executes_append step _ _ _ _).2
    ⟨t,execute,serve⟩⟩,?_⟩,cost.trans samePrice,cost ▸ price⟩
  rw [cost,samePrice]
  exact admit.2

#print axioms named_route

#print axioms values
#print axioms holds_at_home
#print axioms two_separated_record_probes_on_a_formed_carrier
end APFOne.ReturnedSinglet


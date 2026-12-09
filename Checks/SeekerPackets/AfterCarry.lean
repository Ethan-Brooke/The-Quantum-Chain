import AfterProduct
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp emit landed transport analysed_by_flight)
open Seeker.RingTest Seeker.Core Seeker.Settled
open Seeker.Contact (pole Memory send sideIff)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond
  the_rule_for_the_first_way_carries_a_pair_as_a_pair
  the_rule_for_the_second_way_carries_a_pair_as_a_pair)
open Seeker.Origin
open Seeker.Ancestry
open APFMark.Inside (twoModulators)
namespace Seeker.After


variable (b : TiedGrid.Rc → Bool)

theorem bookedFlight (m : Memory) (F : JField) :
    Executes step pre (withBook b m F) (withBook b m (earlier F)) ∧
    Executes step JointTicks.ticks (withBook b m (earlier F)) (withBook b m (arrival F)) :=
  ⟨⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,
   ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩⟩

def loaded (m : Memory) (j : TwoWays.Joint2) :=
  withBook b m (TwoWaysGrid.onlyAtJ home home j)
def bookedGate (m : Memory) (j : TwoWays.Joint2) :=
  withBook b m (arrival (TwoWaysGrid.onlyAtJ home home j))
def delivers (C : NNReal) (hr : Respects C) (m : Memory) (j : TwoWays.Joint2) :=
  let s := bookedGate b m j
  let u := act (writer site) s
  WriterBoundary.ServesAt C hr s u ∧
  Executes step protocol.val.2 (loaded b m j) (ServingMotion.finish u) ∧
  InClass C gTwo (loaded b m j) protocol.val ∧
  (∀ t ∈ (alignTwo C hr site).carried,
    t.val (APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish u)) = true) ∧
  (∀ d : Dist gTwo, supportOf gTwo protocol d = supportOf gTwo (pKeepTwo site) d) ∧
  protocol ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
  resource gTwo protocol.val = resource gTwo (pKeepTwo site).val ∧
  calibration gTwo (resource gTwo protocol.val) = 3

theorem bookedCriterion (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (j : TwoWays.Joint2) :
    delivers b C hr m j ↔ observed j ≠ zeroJ := by
  constructor
  · intro h
    exact (FullLinkedService.service_iff C hc hr (bookedGate b m j)).mp h.1
  · intro h
    have server := (FullLinkedService.service_iff C hc hr (bookedGate b m j)).mpr h
    obtain ⟨first,last⟩ := bookedFlight b m (TwoWaysGrid.onlyAtJ home home j)
    have flight : Executes step JointTicks.run
        (withBook b m (earlier (TwoWaysGrid.onlyAtJ home home j)))
        (ServingMotion.finish (act (writer site) (bookedGate b m j))) :=
      (executes_append step JointTicks.ticks (writeServe site) _ _).mpr
        ⟨_,last,server.2.2.1⟩
    have full : Executes step protocol.val.2 (loaded b m j)
        (ServingMotion.finish (act (writer site) (bookedGate b m j))) :=
      (executes_append step pre JointTicks.run _ _).mpr ⟨_,first,flight⟩
    obtain ⟨s,k⟩ := wholeTask C hr
    refine ⟨server,full,⟨⟨_,full⟩,?_⟩,server.2.2.2.2.2.1,s,k,bill,?_⟩
    · rw [bill]
      exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
    · rw [bill]
      exact ServingMotion.exact_bill site

theorem bookedIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (j : TwoWays.Joint2) :
    InClass C gTwo (loaded b m j) protocol.val ↔ delivers b C hr m j := by
  constructor
  · rintro ⟨⟨endPt,h⟩,_⟩
    obtain ⟨a,ha,rest⟩ := (executes_append step pre JointTicks.run (loaded b m j) endPt).mp h
    obtain ⟨before,ticks⟩ := bookedFlight b m (TwoWaysGrid.onlyAtJ home home j)
    have e := endpoint pre ha before
    subst a
    obtain ⟨t,hb,_,write,_⟩ :=
      (executes_append step JointTicks.ticks (writeServe site) _ endPt).mp rest
    have e := endpoint JointTicks.ticks hb ticks
    subst t
    exact (bookedCriterion b C hc hr m j).mpr write.1
  · exact fun h => h.2.2.1

end Seeker.After

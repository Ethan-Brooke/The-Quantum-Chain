import OriginFlight
import OriginWord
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
namespace Seeker.Origin

set_option maxRecDepth 12000

def initial (m : Memory) (x y : D) := LoadedInlet.blank m (seed x y)
def reached (m : Memory) (x y : D) := LoadedInlet.blank m (earlier (seed x y))
def gate (m : Memory) (x y : D) := LoadedInlet.blank m (arrival (seed x y))
def cut (m : Memory) (x y : D) :=
  CornerScalar.state (gain (sign x) (sign y)) (FirstPairRecord.target site m)

theorem delivery (m : Memory) (x y : D) :
    Executes step pre (initial m x y) (reached m x y) ∧
    Executes step JointTicks.ticks (reached m x y) (gate m x y) ∧
    (initial m x y).1.2 site site = zeroJ ∧ (reached m x y).1.2 site site = zeroJ ∧
    (∀ r, (gate m x y).1.1 r = false) ∧ (gate m x y).2 = m := by
  obtain ⟨empty,still⟩ := emptyBefore (sign x) (sign y)
  exact ⟨⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,empty,still site,fun _ => rfl,rfl⟩

theorem success (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (x y : D) (h : evenPair x y) :
    let z := cut m x y
    let finish := ServingMotion.finish z
    WriterBoundary.ServesAt C hr (gate m x y) z ∧
    z.1.1 (pairKey site) = true ∧ z.2 = m ∧
    Executes step JointTicks.run (reached m x y) finish ∧
    InClass C gTwo (reached m x y) JointTicks.asProtocol.val ∧
    Executes step protocol.val.2 (initial m x y) finish ∧
    InClass C gTwo (initial m x y) protocol.val ∧
    APFB01.physicalClass (InClass C gTwo) finish =
      APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish (FirstPairRecord.target site m)) ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) finish) = true) ∧
    (∀ d : Dist gTwo, supportOf gTwo protocol d = supportOf gTwo (pKeepTwo site) d) ∧
    protocol ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    resource gTwo protocol.val = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo protocol.val) = 3 := by
  dsimp only
  obtain ⟨_,same,write,paid,rest,_,target,joint,go,adm,all,supp,orig,price⟩ :=
    ScaledService.service_from_scaled_filter C hc hr site (arrival (seed x y))
      (gain (sign x) (sign y)) ((gainIff x y).mpr h) (opposed (sign x) (sign y)) m
  obtain ⟨introRun,ticks,_⟩ := delivery m x y
  have last : Executes step JointTicks.run (reached m x y) (ServingMotion.finish (cut m x y)) :=
    (executes_append step JointTicks.ticks (writeServe site) _ _).mpr ⟨_,ticks,go⟩
  have full : Executes step protocol.val.2 (initial m x y) (ServingMotion.finish (cut m x y)) :=
    (executes_append step pre JointTicks.run _ _).mpr ⟨_,introRun,last⟩
  obtain ⟨s,j⟩ := wholeTask C hr
  refine ⟨⟨same,write,go,adm,joint,all,supp,orig,price⟩,paid,rest,last,⟨⟨_,last⟩,?_⟩,
    full,⟨⟨_,full⟩,?_⟩,target,all,s,j,bill,?_⟩
  · rw [JointTicks.resource_identical]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [bill]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [bill]
    exact ServingMotion.exact_bill site

theorem endpoint {g h : Ctx} (w : Word Fr g h) {s : St g} {u v : St h}
    (l : Executes step w s u) (r : Executes step w s v) : u = v := by
  induction w with
  | nil => cases l; cases r; rfl
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,a⟩ := l
    obtain ⟨_,⟨_,rfl⟩,b⟩ := r
    exact ih a b

theorem allInputs (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (x y : D) :
    InClass C gTwo (initial m x y) protocol.val ↔ evenPair x y := by
  constructor
  · rintro ⟨⟨endPt,h⟩,_⟩
    obtain ⟨a,ha,rest⟩ := (executes_append step pre JointTicks.run (initial m x y) endPt).mp h
    obtain ⟨before,ticks,_⟩ := delivery m x y
    have e := endpoint pre ha before
    subst a
    obtain ⟨b,hb,_,write,_⟩ :=
      (executes_append step JointTicks.ticks (writeServe site) (reached m x y) endPt).mp rest
    have e := endpoint JointTicks.ticks hb ticks
    subst b
    rw [exactPhase,← familyPhase]
    exact (answer x y).mp write.1
  · intro h
    exact (success C hc hr m x y h).2.2.2.2.2.2.1

end Seeker.Origin

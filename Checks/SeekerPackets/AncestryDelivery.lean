import AncestrySource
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
namespace Seeker.Ancestry

set_option maxRecDepth 12000


def supplied (m : Memory) (x y : D) := start m (pole x) (pole y)
def mid (m : Memory) (x y : D) := LoadedInlet.blank m (earlier (pattern (pole x) (pole y)))
def arrived (m : Memory) (x y : D) := LoadedInlet.blank m (arrival (pattern (pole x) (pole y)))

theorem gainSame (x y : D) :
    gainPair false (arrival (pattern (pole x) (pole y)) site site) =
      CornerScalar.joint (gain (sign x) (sign y)) TwoWays.singlet := by
  rw [sameReceiver]
  exact opposed _ _


theorem equalAction (m : Memory) (F G : JField) (e : F site site = G site site) :
    act (writer site) (LoadedInlet.blank m F) = act (writer site) (LoadedInlet.blank m G) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change TwoWaysGrid.madePairF site false F = TwoWaysGrid.madePairF site false G
  unfold TwoWaysGrid.madePairF
  rw [e]

theorem sameCut (m : Memory) (x y : D) :
    act (writer site) (arrived m x y) = act (writer site) (gate m x y) :=
  equalAction m _ _ (sameReceiver x y site)

theorem arbitraryFlight (m : Memory) (F : JField) :
    Executes step pre (LoadedInlet.blank m F) (LoadedInlet.blank m (earlier F)) ∧
    Executes step JointTicks.ticks (LoadedInlet.blank m (earlier F)) (LoadedInlet.blank m (arrival F)) :=
  ⟨⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩⟩

theorem incoming (m : Memory) (x y : D) :
    Executes step pre (supplied m x y) (mid m x y) ∧
    Executes step JointTicks.ticks (mid m x y) (arrived m x y) ∧
    (supplied m x y).1.2 site site = zeroJ ∧ 
    (∀ r, (arrived m x y).1.1 r = false) ∧ (arrived m x y).2 = m := by
  have empty : (supplied m x y).1.2 site site = zeroJ := by
    change pattern (pole x) (pole y) site site = _
    simp [pattern,TwoWaysGrid.onlyAtJ,site,home,V3.mk.injEq]
  obtain ⟨a,b⟩ := arbitraryFlight m (pattern (pole x) (pole y))
  exact ⟨a,b,empty,fun _ => rfl,rfl⟩

theorem service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (x y : D) (h : evenPair x y) :
    let z := cut m x y
    let finish := ServingMotion.finish z
    WriterBoundary.ServesAt C hr (arrived m x y) z ∧
    z.1.1 (pairKey site) = true ∧ z.2 = m ∧
    Executes step JointTicks.run (mid m x y) finish ∧
    InClass C gTwo (mid m x y) JointTicks.asProtocol.val ∧
    Executes step protocol.val.2 (supplied m x y) finish ∧
    InClass C gTwo (supplied m x y) protocol.val ∧
    APFB01.physicalClass (InClass C gTwo) finish =
      APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish (FirstPairRecord.target site m)) ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) finish) = true) ∧
    (∀ d : Dist gTwo, supportOf gTwo protocol d = supportOf gTwo (pKeepTwo site) d) ∧
    protocol ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    resource gTwo protocol.val = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo protocol.val) = 3 := by
  dsimp only
  obtain ⟨_,same,write,paid,rest,_,target,joint,go,adm,all,supp,orig,price⟩ :=
    ScaledService.service_from_scaled_filter C hc hr site (arrival (pattern (pole x) (pole y)))
      (gain (sign x) (sign y)) ((gainIff x y).mpr h) (gainSame x y) m
  obtain ⟨introRun,ticks,_⟩ := incoming m x y
  have last : Executes step JointTicks.run (mid m x y) (ServingMotion.finish (cut m x y)) :=
    (executes_append step JointTicks.ticks (writeServe site) _ _).mpr ⟨_,ticks,go⟩
  have full : Executes step protocol.val.2 (supplied m x y) (ServingMotion.finish (cut m x y)) :=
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

theorem accepted (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (x y : D) :
    InClass C gTwo (supplied m x y) protocol.val ↔ evenPair x y := by
  constructor
  · rintro ⟨⟨endPt,h⟩,_⟩
    obtain ⟨a,ha,rest⟩ := (executes_append step pre JointTicks.run (supplied m x y) endPt).mp h
    obtain ⟨before,ticks,_⟩ := incoming m x y
    have e := endpoint pre ha before
    subst a
    obtain ⟨b,hb,_,write,_⟩ :=
      (executes_append step JointTicks.ticks (writeServe site) (mid m x y) endPt).mp rest
    have e := endpoint JointTicks.ticks hb ticks
    subst b
    rw [exactPhase,← familyPhase]
    have k : gainPair false (arrival (pattern (pole x) (pole y)) site site) ≠ zeroJ := write.1
    rw [sameReceiver] at k
    exact (answer x y).mp k
  · intro h
    exact (service C hc hr m x y h).2.2.2.2.2.2.1

end Seeker.Ancestry

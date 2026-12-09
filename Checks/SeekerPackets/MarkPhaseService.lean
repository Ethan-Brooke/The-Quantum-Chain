import MarkPhaseWays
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
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)
open Seeker.Return
open Seeker.FieldGate
open Seeker.Dispatch
open Seeker.Order
open Seeker.Interference
open APFPaper6.TwoWaysGrid (swapJ)
namespace Seeker.MarkPhase


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (lap)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

open APFOne.RelativeRecombination (shifted secondKnock original_second_knock_executes)


open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)

def landedAt (s : Room) := shiftGrid s (fly (lap s.1.2))
def doneAt (s : Room) := ServingMotion.finish (act (writer site) (landedAt s))

theorem landing (s : Room) : Executes step JointTicks.ticks s (landedAt s) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
    _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem paidService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (w : Word Fr gTwo gTwo) {x y : Room} (budget : charge w ⊆ keys)
    (go : Executes step w x y)
    (initial : x.1.1 (pairKey site) = true → Flight site (0,0) x.1.2)
    (present : y.1.1 (pairKey site) = true) :
    let u := w.append JointTicks.run
    let z := landedAt y
    way true y.1.2 = way false y.1.2 ∧
    (answer y.1.2 = zeroJ ↔ way true y.1.2 = zeroJ) ∧
    (WriterBoundary.ServesAt C hr z (act (writer site) z) ↔ way true y.1.2 ≠ zeroJ) ∧
    charge u = keys ∧ calibration gTwo (charge u) = 3 ∧
    (way true y.1.2 ≠ zeroJ → Executes step u x (doneAt y) ∧
      InClass C gTwo x ⟨gTwo,u⟩ ∧ satisfies C hr (doneAt y)) := by
  obtain ⟨e,_,iff0⟩ := reinforced _ (paidFixed w budget go initial present)
  have rule : WriterBoundary.ServesAt C hr (landedAt y) (act (writer site) (landedAt y)) ↔
      way true y.1.2 ≠ zeroJ :=
    (FullLinkedService.service_iff C hc hr _).trans (not_congr iff0)
  have j : charge JointTicks.run = keys := JointTicks.resource_identical
  have price : charge (w.append JointTicks.run) = keys := by
    rw [charge_append,j,Finset.union_eq_right.mpr budget]
  refine ⟨e,iff0,rule,price,?_,?_⟩
  · rw [price]; exact ServingMotion.exact_bill site
  intro nz
  have serv := rule.mpr nz
  have run : Executes step (w.append JointTicks.run) x (doneAt y) :=
    (executes_append step _ _ _ _).mpr ⟨y,go,
      (executes_append step JointTicks.ticks (writeServe site) _ _).mpr
        ⟨_,landing y,serv.2.2.1⟩⟩
  refine ⟨run,⟨⟨_,run⟩,?_⟩,serv.2.2.2.2.2.1⟩
  change calibration gTwo (charge (w.append JointTicks.run)) ≤ _
  rw [price]
  exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

theorem noOneSidedChange {F G : JField} (a : Flight site (0,0) F)
    (b : Flight site (0,0) G) (same : way false F = way false G) :
    way true F = way true G :=
  (sameWays _ (flightFixed a)).trans (same.trans (sameWays _ (flightFixed b)).symm)

theorem noCancellation (w : Word Fr gTwo gTwo) {x y : Room} (live : Live x)
    (budget : charge w ⊆ keys) (go : Executes step w x y) :
    ¬ (way false y.1.2 ≠ zeroJ ∧ answer y.1.2 = zeroJ) := by
  have e := paidFixed w budget go (fun _ => liveFlight x live)
    (GridInterface.book_monotone w go _ live.1)
  obtain ⟨same,_,test⟩ := reinforced _ e
  exact fun h => h.1 (same.symm.trans (test.mp h.2))

end Seeker.MarkPhase

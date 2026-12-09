import DownstreamTable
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
open Seeker.MarkPhase
open Seeker.Coupling
open Seeker.Derivation
namespace Seeker.Downstream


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

open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)

open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)

open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

theorem works (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (s : Room) (ok : signal s ≠ zeroJ) :
    Executes stepQO trial (put relayLink s) (put relayLink (nextRoom s)) ∧
    InClassQO C gTwo (put relayLink s) sameWord.val ∧
    WriterBoundary.ServesAt C hr (cutQ relayLink s) (act (writer site) (cutQ relayLink s)) ∧
    met C hr hq (put relayLink (nextRoom s)) := by
  have kept := (afterWriter s).2
  have srv := (FullLinkedService.service_iff C hc hr (cutQ relayLink s)).mpr ok
  have go : Executes stepQO trial (put relayLink s) (put relayLink (nextRoom s)) :=
    (executes_append stepQO motion (writeServe site) _ _).mpr
      ⟨_,motionRun relayLink s,_,⟨ok,rfl⟩,_,⟨kept,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  refine ⟨go,⟨⟨_,go⟩,?_⟩,srv,resultTransfer C hr hq _ srv.2.2.2.2.2.1⟩
  change calibration gTwo (charge trial) ≤ _
  rw [cost.2.1]
  exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

theorem mustOpen (s : Room) {y : StQ gTwo}
    (go : Executes stepQO trial (put relayLink s) y) : signal s ≠ zeroJ := by
  obtain ⟨z,pre,_,⟨guard,_⟩,_⟩ :=
    (executes_append stepQO motion (writeServe site) _ _).mp go
  have e := uniqueQ _ pre (motionRun relayLink s)
  subst z
  exact guard

theorem firstLive (a : Bool) (m : Memory) : signal (start site a m) ≠ zeroJ := by
  change gainPair false (twiceQ relayLink (Coupling.source a) site site) ≠ zeroJ
  rw [firstTable]
  cases a <;> decide

theorem secondLive (a : Bool) (m : Memory) :
    signal (released a m) ≠ zeroJ ↔ a = false := by
  rw [reachedSignal]
  cases a <;> decide

theorem secondAdmission (C : NNReal) (hc : 1 ≤ C) (a : Bool) (m : Memory) :
    InClassQO C gTwo (put relayLink (released a m)) sameWord.val ↔ a = false := by
  constructor
  · rintro ⟨⟨y,go⟩,_⟩
    exact (secondLive a m).mp (mustOpen (released a m) go)
  · intro h
    exact (works C hc (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc)
      (Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc)
      _ ((secondLive a m).mpr h)).2.1

def twice := trial.append trial

theorem priceTwice : charge twice = keys ∧ calibration gTwo (charge twice) = 3 := by
  have bill : charge twice = keys := by
    simp only [twice,charge_append,cost.2.1,Finset.union_idempotent]
  refine ⟨bill,?_⟩
  rw [bill]
  exact ServingMotion.exact_bill site

end Seeker.Downstream

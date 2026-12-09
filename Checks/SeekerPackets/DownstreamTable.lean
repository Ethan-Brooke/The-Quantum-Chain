import DeriveResult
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

def relayLink : LinksQ := fun k p =>
  if k = 0 ∧ p.y = 1 ∧ (p.z = 1 ∨ p.z = -1) then
    if p.x = -1 then 1 else if p.x = 0 then 2 else 0
  else 0

def initialPair (a : Bool) : TwoWays.Joint2 :=
  if a then (⟨0,0,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,0,4,0⟩,⟨4,4,0,0⟩)
def returnPair : TwoWays.Joint2 := (⟨0,0,0,0⟩,⟨0,-16,0,0⟩)

set_option maxRecDepth 32000
set_option maxHeartbeats 9000000

theorem firstTable (a : Bool) :
    gainPair false (twiceQ relayLink (Coupling.source a) site site) = initialPair a := by
  cases a <;> rfl

theorem secondTable (a : Bool) :
    gainPair false (twiceQ relayLink (onlyAtJ site site (initialPair a)) site site) =
      if a then zeroJ else returnPair := by
  cases a <;> rfl

def signal (s : Room) := gainPair false (twiceQ relayLink s.1.2 site site)
def nextRoom (s : Room) := ServingMotion.finish (act (writer site) (cutQ relayLink s))
def released (a : Bool) (m : Memory) := nextRoom (start site a m)

theorem afterWriter (s : Room) :
    (nextRoom s).1.2 = onlyAtJ site site (signal s) ∧
      (nextRoom s).1.1 (pairKey site) = true := by
  refine ⟨rfl,?_⟩
  change Function.update s.1.1 (pairKey site) true (pairKey site) = true
  exact Function.update_self ..

theorem reachedSignal (a : Bool) (m : Memory) :
    signal (released a m) = if a then zeroJ else returnPair := by
  have field := (afterWriter (start site a m)).1
  change (released a m).1.2 = onlyAtJ site site
    (gainPair false (twiceQ relayLink (Coupling.source a) site site)) at field
  rw [firstTable] at field
  unfold signal
  rw [field,secondTable]

end Seeker.Downstream

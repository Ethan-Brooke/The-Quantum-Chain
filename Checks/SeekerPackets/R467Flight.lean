import DownstreamResult
import Theorems.Thm_APFClosedWorld_under_calls_44_and_45_as_named_hypotheses_if_each_occupant_step_rests_or_reenters_its_marks_closure_holds_at_a_place_the_second_clause_follows_and_rest_is_needed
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
open Seeker.Downstream APFClosedWorld.Occupant
namespace Seeker.RowBridge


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

def advance (s : Room) : Room := ((s.1.1,passage relayLink s.1.2),s.2)

def ready (s : Room) : Prop := runsQO (writer site) (put relayLink s)

theorem advanceRuns (s : Room) :
    Executes stepQO three (put relayLink s) (put relayLink (advance s)) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem advanceTwice (s : Room) : advance (advance s) = cutQ relayLink s := rfl

theorem heldField (a : Bool) (m : Memory) :
    (released a m).1.2 = onlyAtJ site site (initialPair a) := by
  have eq := (afterWriter (start site a m)).1
  change (released a m).1.2 =
    onlyAtJ site site (gainPair false (twiceQ relayLink (Coupling.source a) site site)) at eq
  rw [firstTable] at eq
  exact eq

theorem guardTrace (a : Bool) (m : Memory) :
    ready (released a m) ∧ ¬ ready (advance (released a m)) ∧
    (ready (advance (advance (released a m))) ↔ a = false) := by
  refine ⟨?_,?_,secondLive a m⟩
  · change gainPair false ((released a m).1.2 site site) ≠ zeroJ
    rw [heldField]
    change gainPair false (initialPair a) ≠ zeroJ
    cases a <;> decide
  · change ¬ (gainPair false (passage relayLink (released a m).1.2 site site) ≠ zeroJ)
    rw [heldField]
    exact fun h => h (by cases a <;> rfl)

theorem advanceFree : charge three = ∅ := by
  simp [three,charge,keptByFragments,keptFrag,TiedGrid.kf]

end Seeker.RowBridge

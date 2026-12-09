import TwoSitesBasis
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
open Seeker.RowBridge
namespace Seeker.FieldNetwork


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

open APFSib.Links (iPow iTurn trueFrom iTurn_apply)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

/-- Comparisons on fields only. No masking operation is inserted in the run. -/
def dropAt (q : V3) (F : JField) : JField := fun p r =>
  if p = site ∧ r = q then zeroJ else F p r
def spreadB := passage relayLink (onlyAtJ site site (initialPair true))
def receive (F : JField) := gainPair false (passage relayLink F site site)

theorem realCancellation :
    receive spreadB = zeroJ ∧
    receive (dropAt corner spreadB) = (⟨0,0,0,4⟩,⟨0,0,0,0⟩) ∧
    receive (onlyAtJ site corner (spreadB site corner)) = (⟨0,0,0,-4⟩,⟨0,0,0,0⟩) :=
  ⟨rfl,rfl,rfl⟩

theorem removingChanges :
    (∀ p q, ¬ (p = site ∧ q = corner) → dropAt corner spreadB p q = spreadB p q) ∧
    receive (dropAt corner spreadB) ≠ zeroJ ∧
    receive (onlyAtJ site corner (spreadB site corner)) ≠ zeroJ := by
  refine ⟨fun p q h => if_neg h,?_,?_⟩
  · rw [realCancellation.2.1]; decide
  · rw [realCancellation.2.2]; decide

end Seeker.FieldNetwork

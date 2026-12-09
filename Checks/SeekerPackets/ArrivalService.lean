import ArrivalMatrix
import ArrivalExecution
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
open Seeker.FieldNetwork
namespace Seeker.Arrival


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
set_option maxHeartbeats 1200000

def latePair (a : Bool) : TwoWays.Joint2 :=
  if a then (⟨0,0,-12,-12⟩,⟨0,12,0,0⟩) else (⟨0,0,-24,0⟩,⟨0,4,0,0⟩)

def freshCut (a : Bool) (m : Memory) := cutQ relayLink (start site a m)
def lateFinish (a : Bool) (m : Memory) := nextRoom (freshCut a m)

theorem lateTable (a : Bool) (m : Memory) :
    Downstream.signal (freshCut a m) = latePair a := by
  change gainPair false (twiceQ relayLink (twiceQ relayLink (onlyAtJ site site
    (FirstPairRecord.rawJoint a))) site site) = _
  rw [longRows,linearReturn,linearReturn]
  cases a <;> rfl

theorem freshLive (a : Bool) (m : Memory) : Downstream.signal (freshCut a m) ≠ zeroJ := by
  rw [lateTable]
  cases a <;> decide

theorem freeMemory (s : Room) : memoryEq (put relayLink s) (put relayLink (cutQ relayLink s)) :=
  ⟨rfl,rfl⟩

theorem oldBook (a : Bool) (m : Memory) :
    (freshCut a m).1.1 (pairKey site) = false ∧
    (cutQ relayLink (freshCut a m)).1.1 (pairKey site) = false ∧
    (lateFinish a m).1.1 (pairKey site) = true ∧
    memoryEq (endpoint m a) (put relayLink (lateFinish a m)) :=
  by
    have run := works 1 le_rfl (each_distinction_of_the_one_world_is_fixed_by_what_can_follow 1 le_rfl)
      (Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow 1 le_rfl)
      (freshCut a m) (freshLive a m)
    exact ⟨rfl,rfl,(afterWriter (freshCut a m)).2,
      memoryRun Coupling.trial (freeMemory (start site a m)) (reaches 1 le_rfl a m) run.1⟩

theorem lateField (a : Bool) (m : Memory) :
    (lateFinish a m).1.2 = onlyAtJ site site (latePair a) := by
  exact (afterWriter (freshCut a m)).1.trans (congrArg (onlyAtJ site site) (lateTable a m))

theorem canRepeat (a : Bool) (m : Memory) : Downstream.signal (lateFinish a m) ≠ zeroJ := by
  unfold Downstream.signal
  rw [lateField]
  cases a
  · exact (shortGuard (-24) 0 0 4).mpr (by decide)
  · exact (shortGuard (-12) (-12) 0 12).mpr (by decide)

theorem everyNonzero (C : NNReal) (hc : 1 ≤ C) (s : Room) (a b c d : ℤ)
    (shape : s.1.2 = FieldNetwork.launch a b c d) :
    (InClassQO C gTwo (put relayLink s) sameWord.val ↔ c ≠ 0 ∨ d ≠ 0) ∧
    (InClassQO C gTwo (put relayLink (cutQ relayLink s)) sameWord.val ↔
      FieldNetwork.opposed a b c d ≠ zeroJ) ∧
    (InClassQO C gTwo (put relayLink s) laterWord.val ↔
      FieldNetwork.opposed a b c d ≠ zeroJ) := by
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
  have admit (t : Room) : InClassQO C gTwo (put relayLink t) sameWord.val ↔
      Downstream.signal t ≠ zeroJ := by
    constructor
    · rintro ⟨⟨y,go⟩,_⟩
      exact mustOpen t go
    · exact fun ok => (works C hc hr hq t ok).2.1
  have e : Downstream.signal (cutQ relayLink s) ≠ zeroJ ↔ FieldNetwork.opposed a b c d ≠ zeroJ := by
    change gainPair false (twiceQ relayLink (twiceQ relayLink s.1.2) site site) ≠ zeroJ ↔ _
    rw [shape]
    exact longGuard a b c d
  refine ⟨(admit s).trans ?_,(admit _).trans e,?_⟩
  · unfold Downstream.signal
    rw [shape]
    exact shortGuard a b c d
  · constructor
    · rintro ⟨⟨z,go⟩,_⟩
      obtain ⟨u,x,y⟩ := (executes_append stepQO motion Coupling.trial _ _).mp go
      have eq := uniqueQ _ x (motionRun relayLink s)
      subst u
      exact e.mp (mustOpen _ y)
    · intro ok
      exact (beforeAndAfter C hc hr hq s (e.mpr ok)).2.2.2.2.2.1

end Seeker.Arrival

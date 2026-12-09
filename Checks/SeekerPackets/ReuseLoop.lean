import ReuseResult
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
open Seeker.Arrival
namespace Seeker.Reuse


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
set_option maxHeartbeats 1800000

open APFOne.RelativeRead (knockWord)
open APFOne.Quarter (gaugeQO what_can_follow_in_the_quarter_turn_one_world_is_unchanged_by_a_turn)

theorem invariantTest (C : NNReal) (hc : 1 ≤ C) (m : Memory) (late : Bool)
    (f g : V3 → Count) :
    InClassQO C gTwo (gaugeQO false g (gaugeQO true f (resultState late m))) sameWord.val ↔
      late = true := by
  rw [what_can_follow_in_the_quarter_turn_one_world_is_unchanged_by_a_turn,
    what_can_follow_in_the_quarter_turn_one_world_is_unchanged_by_a_turn]
  exact (gates C hc (lastMode late m) false).1.trans (by simp [permit])

theorem otherProduct (C : NNReal) (hc : 1 ≤ C) (m : Memory) (n : ℕ) (k : Bool) (ks : List Bool) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    let t := rotated n m
    let s := released false t
    let w := (schedule n false).append (plan (k :: ks))
    met C hr hq (put relayLink s) ∧ served C hr hq (true :: k :: ks) s ∧
    InClassQO C gTwo (loadAt flat relayLink false m) ⟨gTwo,w⟩ := by
  intro hr hq t s w
  have a : mode s true := ⟨4,0,4,4,heldField false t,by decide,by decide⟩
  have ok (xs : List Bool) : accepts true xs := fun _ _ => .inr rfl
  obtain ⟨_,_,first,_,_,_,_,_,_,_,done,_⟩ := freshFork C hc t false
  obtain ⟨go,all,_⟩ := allStagesPaid C hc hr hq (true :: k :: ks) a (ok _)
  obtain ⟨z,left,right⟩ := (executes_append stepQO (leg true) (plan (k :: ks)) _ _).mp go
  have mid : Executes stepQO (remaining false) (put relayLink (freshCut false t)) z :=
    (executes_append stepQO (writeServe site) (leg true) _ _).mpr ⟨_,first,left⟩
  have before : Executes stepQO (schedule n false) (loadAt flat relayLink false m) z :=
    (executes_append stepQO motion _ _ _).mpr ⟨_,motionRun relayLink (start site false m),
      (circleAtReturn false n m (remaining false) _).mpr mid⟩
  refine ⟨done,all,⟨⟨_,(executes_append stepQO (schedule n false) (plan (k :: ks)) _ _).mpr
    ⟨_,before,right⟩⟩,?_⟩⟩
  change calibration gTwo (charge w) ≤ _
  rw [(furtherUse C hc n m false k ks).1]
  exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

/-- Only the split between the original products under ONE identical
experiment is used to infer loop parity. -/
theorem loopFromSchedule (C : NNReal) (hc : 1 ≤ C) (m : Memory) (n : ℕ)
    (k : Bool) (ks : List Bool) (early : false ∈ k :: ks) :
    let w := (schedule n false).append (plan (k :: ks))
    InClassQO C gTwo (loadAt flat relayLink false m) ⟨gTwo,w⟩ ∧
    ¬ InClassQO C gTwo (loadAt flat relayLink true m) ⟨gTwo,w⟩ ∧
    charge w = keys ∧ OddLoop relayLink := by
  intro w
  have yes := (otherProduct C hc m n k ks).2.2
  obtain ⟨pay,_,iff⟩ := furtherUse C hc n m false k ks
  have no : ¬ InClassQO C gTwo (loadAt flat relayLink true m) ⟨gTwo,w⟩ := by
    intro hit
    exact ((iff.mp hit).resolve_left (by decide)) early
  exact ⟨yes,no,pay,(needsOddLoop C w (by rw [pay]) flat relayLink m
    (fun e => no (e.mp yes))).resolve_left noTurn⟩

end Seeker.Reuse

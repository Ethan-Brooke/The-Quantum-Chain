import ReuseWords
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

/-- false means 6 then 12. true means 12 then 6. Both start with the same six. -/
def firstEnd (late : Bool) (m : Memory) := if late then lateFinish true m else released true m
def finalRoom (late : Bool) (m : Memory) := leave (!late) (firstEnd late m)
def firstTail (late : Bool) := if late then Coupling.trial else writeServe site
def remaining (late : Bool) := (firstTail late).append (leg (!late))

theorem initialMode (late : Bool) (m : Memory) : mode (firstEnd late m) late := by
  cases late
  · exact ⟨-4,0,0,0,heldField true m,by decide,by decide⟩
  · exact ⟨-12,-12,0,12,lateField true m,by decide,by decide⟩

theorem lastMode (late : Bool) (m : Memory) : mode (finalRoom late m) late :=
  preserved (initialMode late m) (!late) (by cases late <;> simp [permit])

theorem pairValue (m : Memory) :
    (finalRoom false m).1.2 = FieldNetwork.launch 72 24 0 0 ∧
    (finalRoom true m).1.2 = FieldNetwork.launch 0 0 24 (-24) := by
  exact ⟨longField (released true m) (-4) 0 0 0 (heldField true m),
    shortField (lateFinish true m) (-12) (-12) 0 12 (lateField true m)⟩

theorem sameMemory (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    memoryEq (put relayLink (finalRoom false m)) (put relayLink (finalRoom true m)) := by
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
  have u := (works C hc hr hq (arrived true m) (stillLive true m)).1
  have v := (works C hc hr hq (lateFinish true m) (canRepeat true m)).1
  have init := (oldBook true m).2.2.2
  have same : memoryEq (put relayLink (arrived true m)) (put relayLink (lateFinish true m)) :=
    ⟨(freeMemory (released true m)).1.symm.trans init.1,
      (freeMemory (released true m)).2.symm.trans init.2⟩
  exact memoryRun Coupling.trial same u v

theorem remainderCost (late : Bool) : charge (remaining late) = keys := by
  have a : charge (firstTail late) = keys := by
    cases late
    · exact bill_at_every_phase 0 site
    · exact Coupling.cost.2.1
  rw [remaining,charge_append,a,price,Finset.union_idempotent]

theorem twoServices (C : NNReal) (hc : 1 ≤ C) (late : Bool) (m : Memory) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    let t := put relayLink (freshCut true m)
    let y := put relayLink (firstEnd late m)
    let z := put relayLink (finalRoom late m)
    Executes stepQO (firstTail late) t y ∧ met C hr hq y ∧
    Executes stepQO (leg (!late)) y z ∧ met C hr hq z ∧ Executes stepQO (remaining late) t z := by
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
  obtain ⟨_,_,u,_,v,_,_,_,_,_,f,g,_⟩ := freshFork C hc m true
  have h : Executes stepQO (firstTail late) (put relayLink (freshCut true m))
      (put relayLink (firstEnd late m)) ∧ met C hr hq (put relayLink (firstEnd late m)) := by
    cases late
    · exact ⟨u,f⟩
    · exact ⟨v,g⟩
  obtain ⟨r,_,z⟩ := runOne C hc hr hq (initialMode late m) (!late) (by cases late <;> simp [permit])
  exact ⟨h.1,h.2,r,z,(executes_append stepQO (firstTail late) (leg (!late)) _ _).mpr ⟨_,h.1,r⟩⟩

end Seeker.Reuse

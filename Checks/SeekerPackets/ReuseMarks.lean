import ReusePair
import ReuseKnocks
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

abbrev marksOnly := Word APFMark.Words.Fr twoModulators twoModulators
def between (w : marksOnly) (b : Bool) :=
  motion.append ((liftMarks (0,0) w).append (remaining b))

theorem noAdditionalKey (w : marksOnly) : charge (liftMarks (0,0) w) ⊆ keys := by
  change keptByFragments (Rec := Rec) keptFrag gTwo (liftMarks (0,0) w) ⊆ keys
  rw [a_carried_marks_word_keeps_what_it_keeps_alone,Dispatch.keys,ServingMotion.original_records]
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
  exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem priceBetween (w : marksOnly) (b : Bool) : charge (between w b) = keys := by
  rw [between,charge_append,Coupling.cost.1,Finset.empty_union,charge_append,remainderCost]
  exact Finset.union_eq_right.mpr (noAdditionalKey w)

/-- Whatever the marks actually compute at the first return, both full
timings are available on that very output. No successful mark test is assumed
to exist for a word that fails. -/
theorem afterAnyMarks (C : NNReal) (hc : 1 ≤ C) (m : Memory) (w : marksOnly) (x : StQ gTwo)
    (run : Executes stepQO (liftMarks (0,0) w) (put relayLink (freshCut true m)) x) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    x = put relayLink (freshCut true x.2) ∧
    ∀ b, charge (between w b) = keys ∧
      Executes stepQO (firstTail b) x (put relayLink (firstEnd b x.2)) ∧
      met C hr hq (put relayLink (firstEnd b x.2)) ∧
      Executes stepQO (leg (!b)) (put relayLink (firstEnd b x.2)) (put relayLink (finalRoom b x.2)) ∧
      met C hr hq (put relayLink (finalRoom b x.2)) ∧
      Executes stepQO (between w b) (loadAt flat relayLink true m) (put relayLink (finalRoom b x.2)) ∧
      InClassQO C gTwo (loadAt flat relayLink true m) ⟨gTwo,between w b⟩ := by
  have grid := ((Quarter.a_marks_word_runs_in_the_quarter_turn_one_world_as_in_the_one_world
    (0,0) w _ _).mp run).2
  have eq : x = put relayLink (freshCut true x.2) := Prod.ext grid rfl
  refine ⟨eq,?_⟩
  intro b
  obtain ⟨first,f,second,g,tail⟩ := twoServices C hc b x.2
  have first' := (congrArg (fun t => Executes stepQO (firstTail b) t
    (put relayLink (firstEnd b x.2))) eq).mpr first
  have tail' := (congrArg (fun t => Executes stepQO (remaining b) t
    (put relayLink (finalRoom b x.2))) eq).mpr tail
  have go : Executes stepQO (between w b) (loadAt flat relayLink true m)
      (put relayLink (finalRoom b x.2)) :=
    (executes_append stepQO motion _ _ _).mpr ⟨_,motionRun relayLink (start site true m),
      (executes_append stepQO _ _ _ _).mpr ⟨_,run,tail'⟩⟩
  refine ⟨priceBetween w b,first',f,second,g,go,⟨⟨_,go⟩,?_⟩⟩
  change calibration gTwo (charge (between w b)) ≤ _
  rw [priceBetween]
  exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

theorem equalMarkTests (C : NNReal) (hc : 1 ≤ C) (m : Memory)
    (w : WordFrom APFMark.Words.Fr twoModulators) :
    let t := (⟨((0,0),w.1),liftMarks (0,0) w.2⟩ : WordFrom Fr gTwo)
    InClassQO C gTwo (put relayLink (finalRoom false m)) t ↔
    InClassQO C gTwo (put relayLink (finalRoom true m)) t := by
  dsimp only
  rw [Quarter.a_marks_word_can_follow_in_the_quarter_turn_one_world_exactly_when_it_can_in_the_marks
      C (0,0) twoModulators _ w,
    Quarter.a_marks_word_can_follow_in_the_quarter_turn_one_world_exactly_when_it_can_in_the_marks
      C (0,0) twoModulators _ w,(sameMemory C hc m).2]

end Seeker.Reuse

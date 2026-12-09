import CostPrefix
import Definitions.Def_APFB07a_ProtocolBinding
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
open Seeker.Reuse
namespace Seeker.Cost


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
set_option maxHeartbeats 250000


theorem keepField (s t : Room) (e : s.1.2 = t.1.2) (b : Bool) :
    (leave b s).1.2 = (leave b t).1.2 := by
  cases b
  · change (nextRoom s).1.2 = (nextRoom t).1.2
    rw [(afterWriter s).1,(afterWriter t).1]
    unfold Downstream.signal
    rw [e]
  · change (nextRoom (cutQ relayLink s)).1.2 = (nextRoom (cutQ relayLink t)).1.2
    rw [(afterWriter _).1,(afterWriter _).1]
    change onlyAtJ site site (gainPair false (twiceQ relayLink (twiceQ relayLink s.1.2)
      site site)) = onlyAtJ site site (gainPair false (twiceQ relayLink (twiceQ relayLink t.1.2) site site))
    rw [e]

theorem terminalField (late : Bool) (m : Memory) :
    (terminal late m).1.2 = (finalRoom late m).1.2 :=
  keepField (middle late m) (firstEnd late m) (by cases late <;> rfl) (!late)

theorem terminalMode (late : Bool) (m : Memory) : mode (terminal late m) late :=
  preserved (liveMiddle late m) (!late) (by cases late <;> simp [permit])

theorem actualMinimum (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (late : Bool) (m : Memory) :
    let z := put relayLink (terminal late m)
    let t := cutQ relayLink (enter (!late) (middle late m))
    cheapest C hr hq (candidate late) ∧ bill (candidate late) = 3 ∧
    Executes stepQO (joined late) (loadAt flat relayLink true m) z ∧
    InClassQO C gTwo (loadAt flat relayLink true m) (candidate late).val ∧
    WriterBoundary.ServesAt C hr t (act (writer site) t) ∧ met C hr hq z ∧
    (InClassQO C gTwo z sameWord.val ↔ late = true) := by
  obtain ⟨run,srv,done⟩ := runOne C hc hr hq (liveMiddle late m) (!late)
    (by cases late <;> simp [permit])
  have go : Executes stepQO (joined late) (loadAt flat relayLink true m)
      (put relayLink (terminal late m)) :=
    (executes_append stepQO (flyFor late) _ _ _).mpr ⟨_,beforeRun late m,
      (executes_append stepQO pairRead _ _ _).mpr ⟨_,midRun late m,run⟩⟩
  obtain ⟨best,pay⟩ := bothCandidates C hc hr hq late
  refine ⟨best,pay,go,⟨⟨_,go⟩,?_⟩,srv,done,?_⟩
  · change calibration gTwo (charge (joined late)) ≤ _
    rw [candidateKeys]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · exact (gates C hc (terminalMode late m) false).1.trans (by simp [permit])

theorem sameBookMarks (m : Memory) :
    memoryEq (put relayLink (terminal false m)) (put relayLink (terminal true m)) :=
  by
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow 1 le_rfl
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow 1 le_rfl
    have mid : memoryEq (put relayLink (middle false m)) (put relayLink (middle true m)) :=
      memoryRun pairRead (freeMemory (freshCut true m)) (midRun false m) (midRun true m)
    have same : memoryEq (put relayLink (cutQ relayLink (middle false m)))
        (put relayLink (middle true m)) :=
      ⟨(freeMemory (middle false m)).1.symm.trans mid.1,
        (freeMemory (middle false m)).2.symm.trans mid.2⟩
    have left := (works 1 le_rfl hr hq _ ((gates 1 le_rfl (liveMiddle false m) true).2.mpr
      (.inl rfl))).1
    have right := (works 1 le_rfl hr hq _ ((gates 1 le_rfl (liveMiddle true m) false).2.mpr
      (.inr rfl))).1
    exact memoryRun Coupling.trial same left right

theorem noPriceDecision (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) :
    ¬ ∃ f : Finset (Rec gTwo) → Prop, ∀ b : Bool,
      (f (resource gTwo (candidate b).val) ↔
        InClassQO C gTwo (put relayLink (terminal b m)) sameWord.val) := by
  rintro ⟨f,h⟩
  have e (b : Bool) : f keys ↔ b = true := by
    rw [← candidateKeys b]
    exact (h b).trans (actualMinimum C hc hr hq b m).2.2.2.2.2.2
  exact Bool.false_ne_true ((e false).mp ((e true).mpr rfl))

end Seeker.Cost

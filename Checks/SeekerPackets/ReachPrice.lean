import ReachVisit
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
open Seeker.Cost
open Seeker.LinkedScale
namespace Seeker.SourceReach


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

open APFSib.Links (tickFirstThrough)
open APFOne.CornerScalar (num joint field state)

set_option maxHeartbeats 2400000
set_option maxRecDepth 64000

open Seeker.CommonFlight

def follow := motion.append Coupling.trial
def longer := prefixP.append follow

theorem atRow (m : Memory) :
    Executes stepQO prefixR (loadAt flat relayLink false m) (put relayLink (rStage m)) := by
  have ok : openFirstAt site false (freshCut false m).1.2 := by
    refine ⟨inlet,?_⟩
    rw [(visits m).1]
    change (⟨0,0,-1,-1⟩ : Num4) ≠ ⟨0,0,0,0⟩
    decide
  exact (executes_append stepQO motion (Word.single retainRow) _ _).mpr
    ⟨_,motionRun relayLink (start site false m),_,⟨ok,rfl⟩,rfl⟩

theorem atPlace (m : Memory) :
    Executes stepQO prefixP (loadAt flat relayLink false m) (put relayLink (pStage m)) := by
  have ok : openSecondAt inlet false (rStage m).1.2 := by
    refine ⟨site,?_⟩
    rw [(rowResult m).1]
    simp [TwoWays.secondOpen,MarkWorld.SideOpen,dotJ]
  exact (executes_append stepQO prefixR (Word.single retainPlace) _ _).mpr
    ⟨_,atRow m,_,⟨ok,rfl⟩,rfl⟩

theorem costs :
    charge (prefixR.append follow) = insert (Sum.inl rKey) keys ∧
    charge longer = insert (Sum.inl pKey) (insert (Sum.inl rKey) keys) := by
  have t : charge (Word.single retainRow) = {Sum.inl rKey} := (oneCharge false).1
  have u : charge (Word.single retainPlace) = {Sum.inl pKey} := by
    simp [charge,Word.single,retainPlace,pKey,keptByFragments,keptFrag,TiedGrid.kf,inlE]
  have f : charge follow = keys := laterKeys
  unfold longer prefixP prefixR
  simp only [charge_append,f,Coupling.cost.1,t,u,Finset.empty_union,
    Finset.singleton_union]
  refine ⟨trivial,?_⟩
  ext k
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem prices :
    calibration gTwo (charge (prefixR.append follow)) = 4 ∧
    calibration gTwo (charge longer) = 5 := by
  have r : Sum.inl rKey ∉ keys := fun a => Sum.inl_ne_inr (MarkPhase.oneKey _ a)
  have d : Sum.inl pKey ∉ keys := fun a => Sum.inl_ne_inr (MarkPhase.oneKey _ a)
  have t : Sum.inl pKey ∉ insert (Sum.inl rKey) keys := by
    simp [d,show pKey ≠ rKey by decide]
  have e : calibration gTwo keys = 3 := ServingMotion.exact_bill site
  rw [costs.1,costs.2]
  unfold calibration at *
  rw [Finset.card_insert_of_notMem t,Finset.card_insert_of_notMem r]
  norm_num [e]

theorem paidRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C) (m : Memory) :
    let s := pStage m
    let t := cutQ relayLink s
    let c := cutQ relayLink t
    let z := put relayLink (nextRoom t)
    Executes stepQO longer (loadAt flat relayLink false m) z ∧
    Executes stepQO Coupling.trial (put relayLink t) z ∧
    WriterBoundary.ServesAt C hr c (act (writer site) c) ∧ met C hr hq z ∧
    z.1.1.2 = onlyAtJ site site (FieldNetwork.opposed 0 0 4 4) ∧
    z.1.1.1 rKey = true ∧ z.1.1.1 pKey = true ∧ z.1.1.1 (pairKey site) = true ∧
    (InClassQO C gTwo (loadAt flat relayLink false m) ⟨gTwo,longer⟩ ↔ 3 ≤ C) := by
  intro s t c z
  have out : Downstream.signal t = gain seedGain true := by
    change selected relayLink (twiceQ relayLink (pStage m).1.2) = _
    rw [(isolated m).1]
    exact realGain seedGain true m
  have nz : Downstream.signal t ≠ zeroJ := by rw [out]; decide
  obtain ⟨_,last,_,srv,tail,_,done⟩ := beforeAndAfter C hc hr hq s nz
  have go : Executes stepQO longer (loadAt flat relayLink false m) z :=
    (executes_append stepQO prefixP follow _ _).mpr ⟨_,atPlace m,tail⟩
  refine ⟨go,last,srv,done,?_,persistent _ tail _ (isolated m).2.1,
    persistent _ tail _ (isolated m).2.2.1,(afterWriter t).2,?_⟩
  · exact (afterWriter t).1.trans (congrArg (onlyAtJ site site) out)
  · have cond : InClassQO C gTwo (loadAt flat relayLink false m) ⟨gTwo,longer⟩ ↔
        calibration gTwo (charge longer) ≤ C + 2 := ⟨fun h => h.2,fun h => ⟨⟨_,go⟩,h⟩⟩
    rw [cond,prices.2,show (5 : NNReal) = 3 + 2 by norm_num]
    exact ⟨fun h => le_of_add_le_add_right h,fun h => add_le_add h le_rfl⟩

end Seeker.SourceReach

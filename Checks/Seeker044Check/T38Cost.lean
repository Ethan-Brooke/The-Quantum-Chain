import T38Run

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
namespace Seeker.Tube038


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

set_option maxHeartbeats 8200000
set_option maxRecDepth 64000

open Seeker.CommonFlight

open Seeker.SourceReach

open APFBridge
open APFOne.FirstPairRecord (rawJoint)
open PairedRead (roomOf kept observe)
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm

def actual (U : LinksQ) (m : Memory) (b : Bool) := seat U (finishAt T (start site b m))
def extra := Coupling.trial.append (trySide true)
def newKey := TiedGrid.wayRec true (0,0) site true

theorem sideTest (C : NNReal) (U : LinksQ) (m : Memory) (b : Bool) :
    InClassQO C gTwo (actual U m b) ⟨gTwo,trySide true⟩ ↔ b = true := by
  rw [sideIffQ]
  change openFirstAt site true (finishAt T (start site b m)).1.2 ↔ _
  rw [(finishData _ _).1,firstT]
  cases b
  · constructor
    · rintro ⟨q,h⟩
      by_cases e : q = site
      · subst q; exact False.elim (h rfl)
      · simp [onlyAtJ,e,TwoWays.firstOpen,zeroJ] at h
    · intro h; contradiction
  · exact iff_of_true ⟨site,by change (⟨0,0,-4,-4⟩ : Num4) ≠ ⟨0,0,0,0⟩; decide⟩ rfl

theorem distinct (C : NNReal) (U : LinksQ) (m : Memory) :
    APFB01.physicalClass (InClassQO C gTwo) (actual U m false) ≠
    APFB01.physicalClass (InClassQO C gTwo) (actual U m true) := by
  intro same
  have e : InClassQO C gTwo (actual U m false) = InClassQO C gTwo (actual U m true) :=
    congrArg (Quot.lift (InClassQO C gTwo) (fun _ _ k => k)) same
  have h := (sideTest C U m true).mpr rfl
  rw [← e,sideTest] at h
  contradiction

theorem accounting :
    charge extra = insert (Sum.inl newKey) keys ∧
    Sum.inl newKey ∉ keys ∧ calibration gTwo (charge extra) = 4 := by
  have n : Sum.inl newKey ∉ keys := fun h => Sum.inl_ne_inr (MarkPhase.oneKey _ h)
  have t : charge extra = insert (Sum.inl newKey) keys := by
    rw [extra,charge_append,Coupling.cost.2.1,(oneCharge true).1,Finset.union_comm,Finset.singleton_union]
    rfl
  refine ⟨t,n,?_⟩
  have e : calibration gTwo keys = 3 := ServingMotion.exact_bill site
  rw [t]
  unfold calibration at *
  rw [Finset.card_insert_of_notMem n]
  norm_num [e]

theorem appendIff (C : NNReal) (hc : 1 ≤ C) (U : LinksQ) (m : Memory) (b : Bool) :
    InClassQO C gTwo (loadAt U T b m) ⟨gTwo,extra⟩ ↔ b = true ∧ 2 ≤ C := by
  have hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  have hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
  have g : Executes stepQO Coupling.trial (loadAt U T b m) (actual U m b) :=
    (original C hc hr hq U _ (firstReady m b).1).1
  have price : calibration gTwo (charge extra) ≤ C+2 ↔ 2 ≤ C := by
    rw [accounting.2.2,show (4 : NNReal) = 2+2 by norm_num]
    exact ⟨fun h => le_of_add_le_add_right h,fun h => add_le_add h le_rfl⟩
  constructor
  · rintro ⟨⟨y,go⟩,cost⟩
    obtain ⟨v,a,d⟩ := (executes_append stepQO Coupling.trial (trySide true) _ _).mp go
    have ve := uniqueQ _ a g
    subst v
    obtain ⟨_,⟨ok,_⟩,_⟩ := d
    exact ⟨(sideTest C U m b).mp ((sideIffQ C _ true).mpr ok),price.mp cost⟩
  · rintro ⟨h,c⟩
    obtain ⟨⟨y,tail⟩,_⟩ := (sideTest C U m b).mpr h
    exact ⟨⟨y,(executes_append stepQO Coupling.trial (trySide true) _ _).mpr ⟨_,g,tail⟩⟩,price.mpr c⟩

end Seeker.Tube038

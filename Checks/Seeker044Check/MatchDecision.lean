import MatchRoom
import MatchService
import MatchTest
import MatchSpan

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
namespace Seeker.ClosureTest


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
open Seeker.CoreTest

noncomputable def datum (L : LinksQ) (m : Memory) :
    Table2 × Table2 × Table2 × Subalgebra ℝ Table2 × Room :=
  (effOf L site e0,effOf L site eY,effOf L site eP,
   Algebra.adjoin ℝ (Set.range (effOf L site)),finishAt L (start site true m))

theorem sameData (m : Memory) : datum alt m = datum relayLink m := by
  unfold datum
  rw [sameThree.1,sameThree.2.1,sameThree.2.2,sameFullAlgebra.1,sameFullAlgebra.2,sameRoomB]

theorem entries :
    effOf relayLink site oppEffect 1 1 = 0 ∧ effOf alt site oppEffect 1 1 = 1 / 16 := by
  rw [portEntry,portEntry,ports.1,ports.2]
  norm_num

theorem differentNext (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) :
    InClassQO C gTwo (loadAt flat alt true m) ⟨gTwo,twice⟩ ∧
    ¬ InClassQO C gTwo (loadAt flat relayLink true m) ⟨gTwo,twice⟩ := by
  constructor
  · have e : proj alt (start site true m) = initialPair true := (keptAlt true m).1
    apply (bIff C hc hr hq alt m e).mpr
    rw [ports.2]
    decide
  · intro h
    exact Bool.noConfusion ((singleBill C hc true m).mp h)

theorem noDecoder (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) :
    ¬ ∃ f : Table2 × Table2 × Table2 × Subalgebra ℝ Table2 × Room → Prop,
      ∀ L, L = alt ∨ L = relayLink →
        (f (datum L m) ↔ InClassQO C gTwo (loadAt flat L true m) ⟨gTwo,twice⟩) := by
  rintro ⟨f,h⟩
  obtain ⟨yes,no⟩ := differentNext C hc hr hq m
  have ok := (h alt (.inl rfl)).mpr yes
  rw [sameData] at ok
  exact no ((h relayLink (.inr rfl)).mp ok)

theorem boundary223 (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    readP alt false = 32 ∧ readP alt true = 0 ∧
    (∀ b, InClassQO C gTwo (loadAt flat alt b m) ⟨gTwo,twice⟩) ∧
    (∀ b, InClassQO C gTwo (loadAt flat relayLink b m) ⟨gTwo,twice⟩ ↔ b = false) ∧
    sameWord ∈ Retarget.joints C (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc)
      gTwo (alignTwo C (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc) site).carried ∧
    charge Coupling.trial = keys ∧ charge twice = keys ∧ calibration gTwo (charge twice) = 3 := by
  have hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  have hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
  refine ⟨(tableAlt false).2.2.trans scores.1,(tableAlt true).2.2.trans scores.2.1,
    ?_,fun b => singleBill C hc b m,(exactTask C hr).1,Coupling.cost.2.1,priceTwice⟩
  intro b
  exact (serveTwice C hc hr hq b m).2.2.2.2.2.2.2.1

end Seeker.ClosureTest

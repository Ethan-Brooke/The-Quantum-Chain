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

/-- Compare equal lengths on a localized packet. The early branch needs
a nonzero v in order to write. The late branch can retain u as well. -/
theorem twoShort (s : Room) (a b c d : ℤ) (h : s.1.2 = FieldNetwork.launch a b c d) :
    (leave false (leave false s)).1.2 = FieldNetwork.launch 0 0 (-8*d) (8*c) := by
  rw [shortField _ _ _ _ _ (shortField s a b c d h)]
  congr 1 <;> ring

theorem equalTicks (C : NNReal) (hc : 1 ≤ C) (s : Room) (a b c d : ℤ)
    (h : s.1.2 = FieldNetwork.launch a b c d) (present : c ≠ 0 ∨ d ≠ 0) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    served C hr hq [false,false] s ∧ served C hr hq [true] s ∧
    charge (plan [false,false]) = keys ∧ charge (plan [true]) = keys ∧
    (finishAll [false,false] s).1.2 = FieldNetwork.launch 0 0 (-8*d) (8*c) ∧
    (finishAll [true] s).1.2 = FieldNetwork.launch (-18*a+6*b) (-6*a-18*b) (8*d) (-8*c) := by
  intro hr hq
  have hmode : mode s true := by
    refine ⟨a,b,c,d,h,?_,iff_of_true present rfl⟩
    simp [FieldNetwork.opposed,zeroJ,Prod.ext_iff]
    omega
  have ok (bs : List Bool) : accepts true bs := fun _ _ => .inr rfl
  exact ⟨(allStagesPaid C hc hr hq _ hmode (ok [false,false])).2.1,
    (allStagesPaid C hc hr hq _ hmode (ok [true])).2.1,totalPrice _ _,totalPrice _ _,
    twoShort s a b c d h,longField s a b c d h⟩

theorem noOrderEffectAfterProjection (s : Room) (a b c d : ℤ)
    (h : s.1.2 = FieldNetwork.launch a b c d) :
    (leave true (leave false s)).1.2 = (leave false (leave true s)).1.2 := by
  rw [longField _ _ _ _ _ (shortField s a b c d h),
    shortField _ _ _ _ _ (longField s a b c d h)]
  congr 1 <;> ring

end Seeker.Reuse

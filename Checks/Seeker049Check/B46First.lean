import B46Lock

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
namespace Seeker.Lift046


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044 Seeker.Reuse045

open APFPaper6.TwoWays (Joint2)

inductive clean46 (A B : Joint2) : Joint2 → Joint2 → Prop
  | start : live42 A → live42 B → wedge46 A B ≠ (0,0) → clean46 A B A B
  | step {x y : Joint2} (i k : ℕ) : clean46 A B x y →
      axis42 i = 0 → axis42 k = 0 → det42 (mat42 i k) ≠ (0,0) →
      clean46 A B (back42 i k x) (back42 i k y)

theorem recover46 {A B x y : Joint2} (h : clean46 A B x y) :
    chain42 A B x y ∧ wedge46 x y ≠ (0,0) := by
  induction h with
  | start a b e => exact ⟨.start a b,e⟩
  | @step x y i k _ u v z ih =>
    have on := occupied42 ih.1
    refine ⟨.step i k ih.1 u v (fun d => z (singular42 i k x on.1 d))
      (fun d => z (singular42 i k y on.2 d)),?_⟩
    rw [transfer46]
    exact fun e => ih.2 (nonzero42 _ _ z e)

theorem cleanPrefix46 {A B x y : Joint2} (h : chain42 A B x y)
    (indep : wedge46 x y ≠ (0,0)) : clean46 A B x y := by
  induction h with
  | start a b => exact .start a b indep
  | @step x y i k _ u v _ _ ih =>
    have prev : wedge46 x y ≠ (0,0) := by
      intro e
      apply indep
      rw [transfer46,e]
      simp [mul42]
    exact .step i k (ih prev) u v (fun z => indep (fullLoss46 i k x y z))

theorem first46 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) (n : ℕ) (a b : Bool) :
    whole46 C m n a b ↔
    ∃ j l i k, clean46 (returned m a n) (returned m b n) j l ∧
      axis42 i = 0 ∧ axis42 k = 0 ∧ det42 (mat42 i k) = (0,0) ∧
      ¬ (covered46 i ∧ covered46 k) ∧ back42 i k j ≠ zeroJ ∧ back42 i k l = zeroJ := by
  rw [total46 C hc hr hq,(decision45 C hc hr hq m n a b).1]
  constructor
  · intro h
    obtain ⟨j,l,i,k,ch,u,v,yes,no,z,_⟩ := dim42 h
    have on := occupied42 ch
    have br : break42 j l := ⟨j,l,i,k,.start on.1 on.2,u,v,yes,no⟩
    have ne := needsTwo46 C hc hr hq m j l on.1 on.2 br
    exact ⟨j,l,i,k,cleanPrefix46 ch ne,u,v,z,fun e => exclude46 e.1 e.2 z,yes,no⟩
  · rintro ⟨j,l,i,k,ch,u,v,_,_,yes,no⟩
    exact ⟨j,l,i,k,(recover46 ch).1,u,v,yes,no⟩

end Seeker.Lift046

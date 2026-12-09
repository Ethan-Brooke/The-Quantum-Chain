import X42Rank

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
namespace Seeker.Kernel042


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041

open APFPaper6.TwoWays (Joint2)

def short42 (i : ℕ) := i = 0 ∨ i = 6 ∨ i = 12

def table42 (n : ℕ) : Num4 × Num4 :=
  if n = 0 then (⟨1,0,0,0⟩,⟨0,0,1,0⟩)
  else if n = 6 then (⟨0,-4,2,2⟩,⟨0,0,-2,-2⟩)
  else (⟨-8,-12,0,-12⟩,⟨-8,8,12,-4⟩)

set_option maxHeartbeats 36000000 in
theorem lookup42 (i : ℕ) (h : short42 i) :
    up42 i site = (table42 i).1 ∧ down42 i site = (table42 i).2 := by
  rcases h with e|e|e <;> subst i <;> exact ⟨rfl,rfl⟩

theorem safe42 (i k : ℕ) (a : short42 i) (b : short42 k) :
    det42 (mat42 i k) ≠ (0,0) := by
  unfold mat42
  rw [(lookup42 i a).1,(lookup42 i a).2,(lookup42 k b).1,(lookup42 k b).2]
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> decide

theorem dim42 {A B : Joint2} (h : break42 A B) :
    ∃ j l i k, chain42 A B j l ∧ axis42 i = 0 ∧ axis42 k = 0 ∧
      back42 i k j ≠ zeroJ ∧ back42 i k l = zeroJ ∧ det42 (mat42 i k) = (0,0) ∧
      mat42 i k ≠ (((0,0),(0,0)),((0,0),(0,0))) ∧ ¬ (short42 i ∧ short42 k) := by
  obtain ⟨j,l,i,k,ch,a,b,on,off⟩ := h
  have eq := singular42 i k l (occupied42 ch).2 off
  refine ⟨j,l,i,k,ch,a,b,on,off,eq,?_,fun s => safe42 i k s.1 s.2 eq⟩
  intro empty
  have rows := rows42 i k j
  rw [empty] at rows
  have r : upper39 (back42 i k j) = (0,0) := rows.1.trans (by apply Prod.ext <;> simp [mul42])
  have t : lower39 (back42 i k j) = (0,0) := rows.2.trans (by apply Prod.ext <;> simp [mul42])
  have aux (z : Joint2) (a : upper39 z = (0,0)) (b : lower39 z = (0,0)) :
      seed42 z = zeroJ := by
    simp only [upper39,lower39,Prod.mk.injEq] at a b
    simp [seed42,gainPair,zeroJ,a.1,a.2,b.1,b.2]
  exact on (aux _ r t)

end Seeker.Kernel042

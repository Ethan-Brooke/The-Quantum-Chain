import CouplingParity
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
namespace Seeker.Coupling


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

open APFSib.Links (tickFirstThrough)
theorem swapAdj (n : ℤ) (F : JField) : transpose (reflectQ n F) = reflectQ n (transpose F) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [transpose,reflectQ,conjJ,adj,swapJ,signAt,add_comm]

theorem firstTurn (k : Fin 3) (L : LinksQ) (h : RealLinks L) (n : ℤ) (F : JField) :
    tickFirstThrough k (L k) (reflectQ n F) =
      reflectQ (n+1) (tickFirstThrough k (L k) F) := by
  change transpose (tickSecondThrough k (L k) (transpose (reflectQ n F))) =
    reflectQ (n+1) (transpose (tickSecondThrough k (L k) (transpose F)))
  rw [swapAdj,secondTurn k L h,swapAdj]

theorem commonTurn (n : ℤ) (F : JField) :
    turnField (reflectQ n F) = reflectQ (n+2) (turnField F) := by
  funext p q
  have e := (stride n p q 0).2.2
  apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,reflectQ,e,turnJ,turnInPlace,uTurn,qmul,conjJ,adj]

theorem witnessSign (n : ℤ) (p q : V3) :
    signAt n p q = -1 ∨ signAt n p q = 1 := by
  unfold signAt parity
  split <;> simp

theorem pairGuard (n : ℤ) (p : V3) (F : JField) (s : Bool) :
    TwoWaysGrid.openPairAt p s (reflectQ n F) ↔ TwoWaysGrid.openPairAt p s F := by
  unfold TwoWaysGrid.openPairAt TwoWaysGrid.pairOpen reflectQ
  rcases witnessSign n p p with e|e <;> cases s <;>
    simp [e,conjJ,adj,gainPair,zeroJ]

theorem pairField (n : ℤ) (p : V3) (F : JField) (s : Bool) :
    TwoWaysGrid.madePairF p s (reflectQ n F) = reflectQ n (TwoWaysGrid.madePairF p s F) := by
  funext u v
  by_cases h : u = p ∧ v = p
  · obtain ⟨rfl,rfl⟩ := h
    cases s <;> simp [TwoWaysGrid.madePairF,onlyAtJ,reflectQ,gainPair,conjJ,adj]
  · simp [TwoWaysGrid.madePairF,onlyAtJ,h,reflectQ,conjJ,adj,zeroJ]

end Seeker.Coupling

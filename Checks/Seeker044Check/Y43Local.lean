import Y43Budget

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
namespace Seeker.Spectrum043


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042

open APFOne.Mirror
def shift43 (p : V3) : V3 := ⟨p.x,p.y,p.z+1⟩
def lift43 (F : Field) : Field := fun p => F (shift43 p)
def local43 (q : V3) (F : Field) : Field :=
  fun p => if p = q then iTurn (F p) else F p
def bounded43 (b : ℤ) (F : Field) := ∀ p : V3, b < p.z → F p = blank43
def unit43 : Num4 := ⟨1,0,0,0⟩

theorem move43 (k : Fin 3) (F : Field) :
    hop T k (lift43 F) = lift43 (hop T k F) := by
  funext p
  have a : MarkGrid.behind k (shift43 p) = shift43 (MarkGrid.behind k p) := by
    fin_cases k <;> simp [shift43,MarkGrid.behind]
  have b : MarkGrid.ahead k (shift43 p) = shift43 (MarkGrid.ahead k p) := by
    fin_cases k <;> rfl
  simp only [hop,lift43,tickThrough,a,b]
  rfl

theorem finite43 (w : List OneStep) (b : ℤ) :
    ∃ c, ∀ F : Field, bounded43 b F → bounded43 c (runThrough T w F) := by
  induction w generalizing b with
  | nil => exact ⟨b,fun _ h => h⟩
  | cons s w ih =>
    cases s with
    | tick k =>
      obtain ⟨c,u⟩ := ih (b+1)
      refine ⟨c,fun F h => u (hop T k F) ?_⟩
      intro p hp
      apply voidHop43
      · apply h
        fin_cases k <;> simp [MarkGrid.behind] <;> omega
      · apply h
        fin_cases k <;> simp [MarkGrid.ahead] <;> omega
    | knock =>
      obtain ⟨c,u⟩ := ih b
      refine ⟨c,fun F h => u (fun p => iTurn (F p)) ?_⟩
      intro p hp
      change iTurn (F p) = blank43
      rw [h p hp]
      rfl
    | make q t =>
      obtain ⟨c,u⟩ := ih q.z
      refine ⟨c,fun F _ => u (AtAPlace.makeAt q t F) ?_⟩
      intro p hp
      have e : p ≠ q := by intro e; subst p; omega
      simp [AtAPlace.makeAt,MarkGrid.onlyAt,e,blank43]

theorem dichotomy43 (w : List OneStep) :
    (∀ F : Field, runThrough T w (lift43 F) = lift43 (runThrough T w F)) ∨
    (∃ c, ∀ F : Field, bounded43 c (runThrough T w F)) := by
  induction w with
  | nil => exact .inl (fun _ => rfl)
  | cons s w ih =>
    cases s with
    | tick k =>
      rcases ih with u|⟨c,v⟩
      · left
        intro F
        change runThrough T w (hop T k (lift43 F)) = _
        rw [move43]
        exact u _
      · exact .inr ⟨c,fun F => v (hop T k F)⟩
    | knock =>
      rcases ih with u|⟨c,v⟩
      · exact .inl (fun F => u (fun p => iTurn (F p)))
      · exact .inr ⟨c,fun F => v (fun p => iTurn (F p))⟩
    | make q t =>
      obtain ⟨c,u⟩ := finite43 w q.z
      right
      refine ⟨c,fun F => u (AtAPlace.makeAt q t F) ?_⟩
      intro p hp
      have e : p ≠ q := by intro e; subst p; omega
      simp [AtAPlace.makeAt,MarkGrid.onlyAt,e,blank43]

theorem noLocal43 (q : V3) (w : List OneStep) :
    ∃ p : V3, runThrough T w (MarkGrid.onlyAt p unit43) ≠
      local43 q (MarkGrid.onlyAt p unit43) := by
  by_contra! h
  rcases dichotomy43 w with a|⟨b,u⟩
  · have e : lift43 (MarkGrid.onlyAt (shift43 q) unit43) = MarkGrid.onlyAt q unit43 := by
      funext p
      have f : shift43 p = shift43 q ↔ p = q := by
        cases p; cases q; simp [shift43]
      simp [lift43,MarkGrid.onlyAt,f]
    have z := a (MarkGrid.onlyAt (shift43 q) unit43)
    rw [e,h,h] at z
    have neq : shift43 q ≠ q := fun E => by
      have g := congrArg V3.z E
      simp [shift43] at g
    have m := congrFun z q
    simp [local43,MarkGrid.onlyAt,lift43,neq] at m
    exact (by decide : iTurn unit43 ≠ unit43) m
  · let p : V3 := ⟨0,0,max b q.z + 1⟩
    have hp : b < p.z := by dsimp [p]; omega
    have ne : p ≠ q := by
      intro e
      have g := congrArg V3.z e
      dsimp [p] at g
      omega
    have m := u (MarkGrid.onlyAt p unit43) p hp
    rw [h] at m
    simp [local43,MarkGrid.onlyAt,ne] at m
    exact (by decide : unit43 ≠ blank43) m

end Seeker.Spectrum043

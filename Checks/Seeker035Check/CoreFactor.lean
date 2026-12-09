import CoreMark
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
namespace Seeker.CoreTest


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

open Seeker.SourceReach

def fieldEq {g : Ctx} (x y : StQ g) : Prop :=
  x.1.1.2 = y.1.1.2 ∧ x.1.2 = y.1.2

theorem separate {g h : Ctx} (f : Fr g h) {x y : StQ g} (eq : fieldEq x y) :
    fieldEq (actQO f x) (actQO f y) := by
  rcases x with ⟨⟨⟨b,F⟩,U,V⟩,m⟩
  rcases y with ⟨⟨⟨d,G⟩,W,Z⟩,n⟩
  change F = G ∧ (U,V) = (W,Z) at eq
  obtain ⟨rfl,t⟩ := eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
  cases f with
  | marks _ k => cases k <;> exact ⟨rfl,rfl⟩
  | knockBoth => exact ⟨rfl,rfl⟩
  | grid _ k => cases k <;> exact ⟨rfl,rfl⟩

theorem anyBackground {g h : Ctx} (w : Word Fr g h) {x y : StQ g} {s t : StQ h}
    (eq : fieldEq x y) (a : Executes stepQO w x s) (b : Executes stepQO w y t) :
    fieldEq s t := by
  induction w with
  | nil => cases a; cases b; exact eq
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,u⟩ := a
    obtain ⟨_,⟨_,rfl⟩,v⟩ := b
    exact ih (separate f eq) u v

theorem commonPhase (F : JField) :
    turnField F = field (0,1) F := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,turnJ,turnInPlace,uTurn,qmul,field,joint,num,cmul]

theorem row467Outputs {K : Type} (P : Place Room K) (ok : OccupantSteps P)
    (eq : ∀ x, P.out (twin x) = P.out x)
    (x : Room) (σ : Nat → K) (n : Nat) :
    P.out (P.run σ (twin x) n) = P.out (P.run σ x n) ∧
    P.recordProfile (twin x) = P.recordProfile x :=
  ⟨(scheduleExact P ok σ n _ _).mpr (eq x),
    records_are_read_off_the_marks P ok.steered_by_marks _ _ (eq x)⟩

theorem originalRest (x : Room) (σ : Nat → Unit) (n : Nat) :
    listed.out (listed.run σ (twin x) n) = listed.out (listed.run σ x n) ∧
    listed.recordProfile (twin x) = listed.recordProfile x :=
  row467Outputs listed listedSteps (fun y => byMemory (twin y) y rfl) x σ n

end Seeker.CoreTest

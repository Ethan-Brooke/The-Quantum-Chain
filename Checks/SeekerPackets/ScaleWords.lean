import ScaleTicks
import FieldContinuation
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
namespace Seeker.LinkedScale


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

theorem can {g h : Ctx} (f : Fr g h) (x : StQ g) :
    runsQO f x ↔ runs f (forgetQ x) := by
  cases f with
  | marks => rfl
  | knockBoth => rfl
  | grid _ t => cases t <;> rfl

theorem singleRun {g h : Ctx} (f : Fr g h) (s : St g) :
    (∃ z, Executes step (.cons f (.nil _)) s z) ↔ runs f s := by
  constructor
  · rintro ⟨_,_,⟨ok,_⟩,_⟩
    exact ok
  · exact fun ok => ⟨_,_,⟨ok,rfl⟩,rfl⟩

theorem guarded (n : Amp) (nz : n ≠ (0,0)) {g h : Ctx} (f : Fr g h) (x : StQ g) :
    runsQO f (rescale n x) ↔ runsQO f x := by
  rw [can,can,← singleRun,← singleRun]
  exact CornerScalar.word n nz _ (forgetQ x)

theorem ordinary (n : Amp) {g h : Ctx} (f : Fr g h) (s : St g) :
    act f (state n s) = state n (act f s) :=
  FieldContinuation.terminal_scaled n (.cons f (.nil _)) s

theorem successor (n : Amp) {g h : Ctx} (f : Fr g h) (x : StQ g) :
    actQO f (rescale n x) = rescale n (actQO f x) := by
  have e := congrArg (fun t : St h => t.1) (ordinary n f (forgetQ x))
  cases f with
  | marks => rfl
  | knockBoth => exact Prod.ext (Prod.ext e rfl) rfl
  | grid _ t =>
    cases t with
    | rd | rdPair | mk | mkPair => exact Prod.ext (Prod.ext e rfl) rfl
    | tick1 => exact Prod.ext (Prod.ext (Prod.ext rfl (first n _ _ _)) rfl) rfl
    | tick2 => exact Prod.ext (Prod.ext (Prod.ext rfl (second n _ _ _)) rfl) rfl

theorem exactRun (n : Amp) (nz : n ≠ (0,0)) {g h : Ctx} (w : Word Fr g h)
    (x : StQ g) (z : StQ h) :
    Executes stepQO w (rescale n x) z ↔
      ∃ y, Executes stepQO w x y ∧ z = rescale n y := by
  induction w with
  | nil =>
    constructor
    · intro e
      exact ⟨x,rfl,by cases e; rfl⟩
    · rintro ⟨_,e,rfl⟩
      cases e
      rfl
  | cons f w ih =>
    constructor
    · rintro ⟨_,⟨ok,rfl⟩,tail⟩
      rw [successor] at tail
      obtain ⟨y,run,e⟩ := (ih _ _).mp tail
      exact ⟨y,⟨_,⟨(guarded n nz f x).mp ok,rfl⟩,run⟩,e⟩
    · rintro ⟨y,⟨_,⟨ok,rfl⟩,tail⟩,rfl⟩
      refine ⟨_,⟨(guarded n nz f x).mpr ok,rfl⟩,?_⟩
      rw [successor]
      exact (ih _ _).mpr ⟨_,tail,rfl⟩

theorem profile (C : NNReal) (n : Amp) (nz : n ≠ (0,0)) {g : Ctx} (x : StQ g) :
    InClassQO C g (rescale n x) = InClassQO C g x := by
  funext ⟨h,w⟩
  apply propext
  constructor
  · rintro ⟨⟨z,go⟩,pay⟩
    obtain ⟨y,run,_⟩ := (exactRun n nz w x z).mp go
    exact ⟨⟨_,run⟩,pay⟩
  · rintro ⟨⟨y,run⟩,pay⟩
    exact ⟨⟨_,(exactRun n nz w x _).mpr ⟨y,run,rfl⟩⟩,pay⟩

theorem physical (C : NNReal) (n : Amp) (nz : n ≠ (0,0)) {g : Ctx} (x : StQ g) :
    APFB01.physicalClass (InClassQO C g) (rescale n x) =
    APFB01.physicalClass (InClassQO C g) x := Quot.sound (profile C n nz x)

end Seeker.LinkedScale

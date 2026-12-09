import U39Receipt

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
namespace Seeker.Round041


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039

/-- Retain precisely the grid instructions, including their axis indices. -/
def attach41 {g h : Ctx} {j : GCtx} (f : Fr g h) (w : Word TiedGrid.Fr h.1 j) :
    Word TiedGrid.Fr g.1 j :=
  match f with
  | .grid _ t => .cons t w
  | .marks _ _ => w
  | .knockBoth _ => w

def trace41 {g h : Ctx} (w : Word Fr g h) : Word TiedGrid.Fr g.1 h.1 :=
  match w with
  | .nil _ => .nil _
  | .cons f v => attach41 f (trace41 v)

def strip41 {g h : Ctx} (w : Word Fr g h) :=
  liftGrid twoModulators (trace41 w)

def checks41 {g h : Ctx} (w : Word Fr g h) (m : APFMark.Words.St g.2) : Prop :=
  match w with
  | .nil _ => True
  | .cons (.grid _ _) v => checks41 v m
  | .cons (.marks _ f) v => APFMark.Words.runs f m ∧ checks41 v (APFMark.Words.act f m)
  | .cons (.knockBoth _) v => checks41 v (APFMark.Inside.knockFirst (knockSecond m))

def possible41 {g h : Ctx} (w : Word Fr g h) (x : StQ g) : Prop :=
  ∃ z, Executes stepQO w x z

theorem head41 {g h k : Ctx} (f : Fr g h) (w : Word Fr h k) (x : StQ g) :
    possible41 (.cons f w) x ↔ runsQO f x ∧ possible41 w (actQO f x) := by
  constructor
  · rintro ⟨z,_,⟨ok,rfl⟩,tail⟩
    exact ⟨ok,z,tail⟩
  · rintro ⟨ok,z,tail⟩
    exact ⟨z,_,⟨ok,rfl⟩,tail⟩

theorem global41 (F : JField) : turnField F = field (0,1) F := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,turnJ,turnInPlace,uTurn,qmul,field,joint,num,cmul]

theorem unchanged41 {g h : Ctx} (w : Word Fr g h) (x : StQ g) :
    possible41 w (rescale (0,1) x) ↔ possible41 w x := by
  have e := LinkedScale.exactRun (0,1) (by decide) w x
  constructor
  · rintro ⟨z,go⟩
    obtain ⟨y,a,_⟩ := (e z).mp go
    exact ⟨_,a⟩
  · rintro ⟨y,go⟩
    exact ⟨_,(e _).mpr ⟨_,go,rfl⟩⟩

theorem factors41 {g h : Ctx} (w : Word Fr g h) (x : StQ g) (m : Memory) :
    possible41 w x ↔ checks41 w x.2 ∧ possible41 (strip41 w) (x.1,m) := by
  induction w with
  | nil => exact iff_of_true ⟨_,rfl⟩ ⟨trivial,_,rfl⟩
  | cons f v ih =>
    rw [head41,ih]
    cases f with
    | grid b t =>
      change _ ↔ checks41 v x.2 ∧ possible41 (.cons (.grid twoModulators t) (strip41 v)) (x.1,m)
      rw [head41]
      exact and_left_comm
    | marks a f =>
      exact and_assoc.symm
    | knockBoth a =>
      change True ∧ checks41 v (APFMark.Inside.knockFirst (knockSecond x.2)) ∧ possible41 (strip41 v)
        (((x.1.1.1,turnField x.1.1.2),x.1.2),m) ↔ checks41 v (APFMark.Inside.knockFirst (knockSecond x.2)) ∧ possible41 (strip41 v) (x.1,m)
      rw [global41,true_and]
      exact and_congr_right fun _ => unchanged41 (strip41 v) (x.1,m)

theorem noDearer41 {g h : Ctx} (w : Word Fr g h) :
    charge (strip41 w) ⊆ charge w := by
  induction w with
  | nil => exact Finset.Subset.refl _
  | cons f w ih =>
    cases f with
    | grid b t => exact Finset.union_subset_union (Finset.Subset.refl _) ih
    | marks | knockBoth => exact Finset.Subset.trans ih Finset.subset_union_right

end Seeker.Round041

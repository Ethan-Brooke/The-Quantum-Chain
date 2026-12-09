import Z44Product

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
namespace Seeker.Split044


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043

def blankBook44 {g : Ctx} (x : StQ g) := ∀ a, x.1.1.1 a = false

def orbit44 (b : Bool) {g : Ctx} (x : StQ g) : Prop :=
  blankBook44 x → x.1.2 = (T,T) ∧ ∃ i k s, s ≠ ((0,0) : Amp) ∧
    g.1.1 = axis42 i ∧ g.1.2 = axis42 k ∧ x.1.1.2 = image44 b i k s

theorem advance44 (b : Bool) {g h : Ctx} (f : Fr g h) (x : StQ g) (hx : orbit44 b x) :
    orbit44 b (actQO f x) := by
  intro clean
  cases f with
  | marks => exact hx clean
  | knockBoth a =>
    obtain ⟨t,i,k,s,nz,u,v,e⟩ := hx clean
    refine ⟨t,i,k,(-s.2,s.1),?_,u,v,?_⟩
    · simp only [ne_eq,Prod.ext_iff] at nz ⊢
      omega
    · change turnField x.1.1.2 = _
      rw [e,global41]
      funext p q
      apply Prod.ext <;> apply Num4.ext <;> simp [image44,field,joint,num,cmul] <;> ring
  | @grid c d m t =>
    cases t with
    | rd | rdPair => exact hx clean
    | mk w p r =>
      have e : Function.update x.1.1.1 (TiedGrid.wayRec w c p r) true (TiedGrid.wayRec w c p r) = false := clean _
      simp at e
    | mkPair p r =>
      have e : Function.update x.1.1.1 (TiedGrid.pairRec c p r) true (TiedGrid.pairRec c p r) = false := clean _
      simp at e
    | tick1 =>
      obtain ⟨t,i,k,s,nz,u,v,e⟩ := hx clean
      refine ⟨t,i+1,k,s,nz,congrArg (·+1) u,v,?_⟩
      change tickFirstThrough (c.1+1) (x.1.2.1 (c.1+1)) x.1.1.2 = _
      change c.1 = _ at u
      rw [e,t,u]
      simp only [image44,base44,LinkedScale.first,prodLeft44]
      rfl
    | tick2 =>
      obtain ⟨t,i,k,s,nz,u,v,e⟩ := hx clean
      refine ⟨t,i,k+1,s,nz,u,congrArg (·+1) v,?_⟩
      change tickSecondThrough (c.2+1) (x.1.2.2 (c.2+1)) x.1.1.2 = _
      change c.2 = _ at v
      rw [e,t,v]
      simp only [image44,base44,LinkedScale.second,prodRight44]
      rfl

theorem keep44 (b : Bool) {g h : Ctx} (w : Word Fr g h) {x : StQ g} {y : StQ h}
    (go : Executes stepQO w x y) (a : orbit44 b x) : orbit44 b y := by
  induction w with
  | nil => cases go; exact a
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := go
    exact ih tail (advance44 b f _ a)

theorem before44 (b : Bool) (m : Memory) {h : Ctx} (w : Word Fr gTwo h) {y : StQ h}
    (go : Executes stepQO w (loadAt T T b m) y) : orbit44 b y :=
  keep44 b w go (fun _ => ⟨rfl,0,0,(1,0),by decide,rfl,rfl,(init44 b).symm⟩)

end Seeker.Split044

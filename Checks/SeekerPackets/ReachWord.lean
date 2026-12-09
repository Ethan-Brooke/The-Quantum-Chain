import ReachMirror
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
namespace Seeker.SourceReach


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

/-- The sign depends only on which of the two original products was used. -/
def sgn (b : Bool) : Amp := if b then (1,0) else (-1,0)
def symmetric (b : Bool) {g : Ctx} (x : StQ g) : Prop :=
  x.1.2.1 = flat ∧ inv g.1.1 x.1.1.2 = field (sgn b) x.1.1.2

theorem atInput (V : LinksQ) (b : Bool) (m : Memory) :
    symmetric b (loadAt flat V b m) := by
  refine ⟨rfl,?_⟩
  change inv 0 (Coupling.source b) = field (sgn b) (Coupling.source b)
  funext p q
  rw [rowTable]
  have e : plane p = site ↔ p = site := by cases p; simp [plane,site]
  by_cases a : p = site ∧ q = site <;> cases b <;>
    simp only [Coupling.source,field,onlyAtJ,e,a,if_true,if_false] <;> rfl

theorem memoryStepQ {g h : Ctx} (f : Fr g h) (x : StQ g) (k : TiedGrid.Rc)
    (a : x.1.1.1 k = true) : (actQO f x).1.1.1 k = true := by
  have up (j : TiedGrid.Rc) : Function.update x.1.1.1 j true k = true := by
    by_cases e : k = j
    · subst k; exact Function.update_self ..
    · rw [Function.update_of_ne e,a]
  cases f with
  | marks | knockBoth => exact a
  | grid _ t =>
    cases t with
    | mk | mkPair => exact up _
    | tick1 | tick2 | rd | rdPair => exact a

theorem persistent {g h : Ctx} (w : Word Fr g h) {x : StQ g} {y : StQ h}
    (run : Executes stepQO w x y) (k : TiedGrid.Rc)
    (a : x.1.1.1 k = true) : y.1.1.1 k = true := by
  induction w with
  | nil => cases run; exact a
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := run
    exact ih tail (memoryStepQ f _ _ a)

theorem preserveOne (b : Bool) {g h : Ctx} (f : Fr g h) (x : StQ g)
    (sym : symmetric b x)
    (unwritten : ∀ k, Sum.inl k ∈ keptFrag gTwo g h f → (actQO f x).1.1.1 k = false) :
    symmetric b (actQO f x) := by
  obtain ⟨fl,e⟩ := sym
  refine ⟨(congrArg Prod.fst (fixedQuarterEdge f x)).trans fl,?_⟩
  cases f with
  | marks => exact e
  | knockBoth =>
    change inv _ (turnField x.1.1.2) = field _ (turnField x.1.1.2)
    rw [commonKnock,e,knockScale]
  | @grid c d u t =>
    cases t with
    | rd | rdPair => exact e
    | tick1 =>
      change inv (c.1+1) (tickFirstThrough (c.1+1) (x.1.2.1 (c.1+1)) x.1.1.2) =
        field _ (tickFirstThrough (c.1+1) (x.1.2.1 (c.1+1)) x.1.1.2)
      change inv c.1 _ = _ at e
      rw [fl,← flatStep,e,LinkedScale.first]
    | tick2 =>
      change inv c.1 (tickSecondThrough (c.2+1) (x.1.2.2 (c.2+1)) x.1.1.2) =
        field _ (tickSecondThrough (c.2+1) (x.1.2.2 (c.2+1)) x.1.1.2)
      change inv c.1 _ = _ at e
      rw [← withAnySecond,e,LinkedScale.second]
    | mk way v s =>
      have bad := unwritten _ (Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩)
      exact False.elim ((Ne.symm Bool.false_ne_true) ((Function.update_self ..).symm.trans bad))
    | mkPair v s =>
      have bad := unwritten _ (Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩)
      exact False.elim ((Ne.symm Bool.false_ne_true) ((Function.update_self ..).symm.trans bad))

theorem beforeWrite (b : Bool) {g h : Ctx} (w : Word Fr g h) {x : StQ g} {y : StQ h}
    (run : Executes stepQO w x y) (sym : symmetric b x)
    (fresh : ∀ k, Sum.inl k ∈ charge w → y.1.1.1 k = false) : symmetric b y := by
  induction w with
  | nil => cases run; exact sym
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := run
    have noWrite : ∀ k, Sum.inl k ∈ keptFrag gTwo _ _ f → (actQO f x).1.1.1 k = false := by
      intro k paid
      cases val : (actQO f x).1.1.1 k with
      | false => rfl
      | true => exact False.elim ((Ne.symm Bool.false_ne_true) ((persistent w tail k val).symm.trans
          (fresh k (Finset.mem_union_left _ paid))))
    exact ih tail (preserveOne b f x sym noWrite)
      (fun k hk => fresh k (Finset.mem_union_right _ hk))

theorem underBill (V : LinksQ) (b : Bool) (m : Memory) (w : Word Fr gTwo gTwo)
    {y : StQ gTwo} (run : Executes stepQO w (loadAt flat V b m) y)
    (paid : charge w ⊆ keys) (fresh : y.1.1.1 (pairKey site) = false) : symmetric b y := by
  apply beforeWrite b w run (atInput _ _ _)
  intro k hk
  rw [MarkPhase.oneKey k (paid hk)]
  exact fresh

end Seeker.SourceReach

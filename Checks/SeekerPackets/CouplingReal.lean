import CouplingTransport
import CouplingPlate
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

def conjugate (n : ℤ) {g : Ctx} (x : StQ g) : StQ g :=
  (((x.1.1.1,reflectQ n x.1.1.2),x.1.2),x.2)
def realState {g : Ctx} (x : StQ g) := RealLinks x.1.2.1 ∧ RealLinks x.1.2.2

theorem realStep {g h : Ctx} (f : Fr g h) (x : StQ g) (n : ℤ)
    (r : realState x) (bill : keptFrag gTwo g h f ⊆ keys) (ok : runsQO f x) :
    ∃ j : ℤ, stepQO g h f (conjugate n x) (conjugate j (actQO f x)) := by
  cases f with
  | marks => exact ⟨n,ok,rfl⟩
  | knockBoth =>
    exact ⟨n+2,trivial,Prod.ext (Prod.ext (Prod.ext rfl (commonTurn _ _).symm) rfl) rfl⟩
  | grid _ t =>
    cases t with
    | rd | rdPair => exact ⟨n,ok,rfl⟩
    | tick1 => exact ⟨n+1,trivial,Prod.ext (Prod.ext (Prod.ext rfl
        (firstTurn _ _ r.1 n _).symm) rfl) rfl⟩
    | tick2 => exact ⟨n+1,trivial,Prod.ext (Prod.ext (Prod.ext rfl
        (secondTurn _ _ r.2 n _).symm) rfl) rfl⟩
    | mk way v s =>
      have token := oneKey _ (bill (Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩))
      exact False.elim (Sum.inl_ne_inr token)
    | mkPair v s =>
      exact ⟨n,(pairGuard n v x.1.1.2 s).mpr ok,
        Prod.ext (Prod.ext (Prod.ext rfl (pairField n v _ s).symm) rfl) rfl⟩

theorem realRun {g h : Ctx} (w : Word Fr g h) {x : StQ g} {y : StQ h} (n : ℤ)
    (r : realState x) (budget : charge w ⊆ keys) (go : Executes stepQO w x y) :
    ∃ j : ℤ, Executes stepQO w (conjugate n x) (conjugate j y) := by
  induction w generalizing n with
  | nil => cases go; exact ⟨n,rfl⟩
  | cons f w ih =>
    obtain ⟨_,⟨ok,rfl⟩,tail⟩ := go
    obtain ⟨j,head⟩ := realStep f x n r (Finset.Subset.trans Finset.subset_union_left budget) ok
    have real : realState (actQO f x) := by
      unfold realState
      rw [fixedQuarterEdge]
      exact r
    obtain ⟨k,rest⟩ := ih j real (Finset.Subset.trans Finset.subset_union_right budget) tail
    exact ⟨k,_,head,rest⟩

def loadAt (U V : LinksQ) (b : Bool) (m : Memory) : StQ gTwo :=
  (((start site b m).1,U,V),m)

theorem rawSwap (U V : LinksQ) (b : Bool) (m : Memory) :
    conjugate 0 (loadAt U V b m) = loadAt U V (!b) m := by
  refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
  change reflectQ 0 (source b) = source (!b)
  funext p q
  by_cases e : p = site ∧ q = site
  · obtain ⟨rfl,rfl⟩ := e
    cases b <;> rfl
  · simp [reflectQ,source,onlyAtJ,e,conjJ,adj,zeroJ]

theorem signsBlind (C : NNReal) {h : Ctx} (w : Word Fr gTwo h) (bill : charge w ⊆ keys)
    (U V : LinksQ) (u : RealLinks U) (v : RealLinks V) (m : Memory) :
    InClassQO C gTwo (loadAt U V false m) ⟨h,w⟩ ↔
    InClassQO C gTwo (loadAt U V true m) ⟨h,w⟩ := by
  have flip (b : Bool) : InClassQO C gTwo (loadAt U V b m) ⟨h,w⟩ →
      InClassQO C gTwo (loadAt U V (!b) m) ⟨h,w⟩ := by
    rintro ⟨⟨y,go⟩,price⟩
    obtain ⟨j,r⟩ := realRun w 0 ⟨u,v⟩ bill go
    rw [rawSwap] at r
    exact ⟨⟨_,r⟩,price⟩
  exact ⟨flip false,flip true⟩

end Seeker.Coupling

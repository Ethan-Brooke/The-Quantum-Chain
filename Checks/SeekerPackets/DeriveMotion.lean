import CouplingResult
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
namespace Seeker.Derivation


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

/-- All individual way guards agree, at every location and every step. -/
theorem unaryGuard (n : ℤ) (w : Bool) (p : V3) (s : Bool) (F : JField) :
    openAt w p s (reflectQ n F) ↔ openAt w p s F := by
  cases w
  · change (∃ q, TwoWays.secondOpen s (reflectQ n F q p)) ↔ ∃ q, TwoWays.secondOpen s (F q p)
    apply exists_congr
    intro q
    rcases witnessSign n q p with e|e <;> cases s <;>
      simp [TwoWays.secondOpen,MarkWorld.SideOpen,reflectQ,conjJ,adj,e]
  · change (∃ q, TwoWays.firstOpen s (reflectQ n F p q)) ↔ ∃ q, TwoWays.firstOpen s (F p q)
    apply exists_congr
    intro q
    rcases witnessSign n p q with e|e <;> cases s <;>
      simp [TwoWays.firstOpen,reflectQ,conjJ,adj,e,Num4.ext_iff]

theorem unaryField (n : ℤ) (w : Bool) (p : V3) (s : Bool) (F : JField) :
    madeF w p s (reflectQ n F) = reflectQ n (madeF w p s F) := by
  funext q r
  cases w
  · by_cases e : r = p
    · subst r
      cases s <;> simp [madeF,madeSecondF,reflectQ,conjJ,adj,TwoWays.gainSecond,MarkWorld.partOn]
    · simp [madeF,madeSecondF,e,reflectQ,conjJ,adj,zeroJ]
  · by_cases e : q = p
    · subst q
      cases s <;> simp [madeF,madeFirstF,reflectQ,conjJ,adj,TwoWays.gainFirst]
    · simp [madeF,madeFirstF,e,reflectQ,conjJ,adj,zeroJ]

theorem allSteps {g h : Ctx} (f : Fr g h) (x : StQ g) (n : ℤ)
    (r : realState x) (ok : runsQO f x) :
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
      exact ⟨n,(unaryGuard n way v s x.1.1.2).mpr ok,
        Prod.ext (Prod.ext (Prod.ext rfl (unaryField n way v s _).symm) rfl) rfl⟩
    | mkPair v s =>
      exact ⟨n,(pairGuard n v x.1.1.2 s).mpr ok,
        Prod.ext (Prod.ext (Prod.ext rfl (pairField n v _ s).symm) rfl) rfl⟩

theorem allWords {g h : Ctx} (w : Word Fr g h) {x : StQ g} {y : StQ h} (n : ℤ)
    (r : realState x) (go : Executes stepQO w x y) :
    ∃ j : ℤ, Executes stepQO w (conjugate n x) (conjugate j y) := by
  induction w generalizing n with
  | nil => cases go; exact ⟨n,rfl⟩
  | cons f w ih =>
    obtain ⟨_,⟨ok,rfl⟩,tail⟩ := go
    obtain ⟨j,head⟩ := allSteps f x n r ok
    have real : realState (actQO f x) := by
      unfold realState
      rw [fixedQuarterEdge]
      exact r
    obtain ⟨k,rest⟩ := ih j real tail
    exact ⟨k,_,head,rest⟩


end Seeker.Derivation

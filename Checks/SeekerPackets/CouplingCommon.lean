import MarkPhaseBoundary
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

/-- Even with arbitrary nonuniform links, a common word cannot pass marks to the grid. -/
theorem linkIndependence {g h : Ctx} (w : Word Fr g h) {x y : StQ g} {u v : StQ h}
    (same : x.1 = y.1) (a : Executes stepQO w x u) (b : Executes stepQO w y v) :
    u.1 = v.1 := by
  induction w with
  | nil => cases a; cases b; exact same
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,leftRun⟩ := a
    obtain ⟨_,⟨_,rfl⟩,rightRun⟩ := b
    apply ih _ leftRun rightRun
    cases f with
    | grid _ k => exact congrArg (Quarter.actQ k) same
    | marks => exact same
    | knockBoth =>
      exact congrArg (fun z : Quarter.SQ => ((z.1.1,turnField z.1.2),z.2)) same

theorem linksCannotListen {g : Ctx} (w : Word Fr g gTwo) {x y : StQ g} {u v : StQ gTwo}
    (same : x.1 = y.1) (a : Executes stepQO w x u) (b : Executes stepQO w y v) :
    runsQO (writer site) u ↔ runsQO (writer site) v := by
  change gainPair false (u.1.1.2 site site) ≠ zeroJ ↔ gainPair false (v.1.1.2 site site) ≠ zeroJ
  rw [linkIndependence w same a b]

theorem uniqueQ {g h : Ctx} (w : Word Fr g h) {x : StQ g} {y z : StQ h}
    (a : Executes stepQO w x y) (b : Executes stepQO w x z) : y = z := by
  induction w with
  | nil => exact a.symm.trans b
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,leftRun⟩ := a
    obtain ⟨_,⟨_,rfl⟩,rightRun⟩ := b
    exact ih leftRun rightRun

end Seeker.Coupling

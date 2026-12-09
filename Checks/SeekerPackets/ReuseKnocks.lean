import ReuseMode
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
namespace Seeker.Reuse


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

open APFOne.RelativeRead (knockWord)
def rotated (n : ℕ) (m : Memory) := knockSecond^[n] m

theorem knockHere (a : Bool) (m : Memory) :
    stepQO gTwo gTwo secondKnock (put relayLink (freshCut a m))
      (put relayLink (freshCut a (knockSecond m))) := by
  refine ⟨trivial,?_⟩
  exact Prod.ext rfl (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two m).2.symm

theorem circleAtReturn (a : Bool) (n : ℕ) (m : Memory)
    (w : Word Fr gTwo gTwo) (y : StQ gTwo) :
    Executes stepQO (knockWord n w) (put relayLink (freshCut a m)) y ↔
    Executes stepQO w (put relayLink (freshCut a (rotated n m))) y := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    have eq : rotated (n+1) m = rotated n (knockSecond m) := Function.iterate_succ_apply ..
    rw [eq,← ih]
    constructor
    · rintro ⟨z,⟨_,e⟩,go⟩
      have same := e.trans (knockHere a m).2.symm
      rw [same] at go
      exact go
    · exact fun go => ⟨_,knockHere a m,go⟩

theorem circleKeys (n : ℕ) (w : Word Fr gTwo gTwo) (e : charge w = keys) :
    charge (knockWord n w) = keys := by
  induction n with
  | zero => exact e
  | succ n ih =>
    change keptFrag gTwo gTwo gTwo secondKnock ∪ charge (knockWord n w) = keys
    rw [ih]
    exact Finset.union_eq_right.mpr (Dispatch.wireCost knockSecondWire)

theorem genuineCycle (m : Memory) (h : held (readsCell (secondOf m))) :
    (∀ n, firstOf (rotated n m) = firstOf m) ∧
    readsCell (secondOf (rotated 4 m)) = readsCell (secondOf m) ∧
    (∀ n, 0 < n → n < 4 → readsCell (secondOf (rotated n m)) ≠ readsCell (secondOf m)) := by
  have u := fun n => APFMark.Wired.knocks_of_the_second_place_are_knocks_of_its_part_and_leave_the_other_part n m
  refine ⟨fun n => (u n).2,?_,?_⟩
  · unfold rotated
    rw [(u 4).1]
    exact APFMark.Inside.with_the_ring_settled_four_knocks_put_the_reading_back _ h
  · intro n lo hi
    unfold rotated
    rw [(u n).1]
    exact APFMark.Inside.with_the_ring_settled_the_reading_is_not_back_before_four_knocks _ h n lo hi

end Seeker.Reuse

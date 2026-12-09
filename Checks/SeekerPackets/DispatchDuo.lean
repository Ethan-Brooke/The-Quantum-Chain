import DispatchUnit
import FieldPolicy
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
namespace Seeker.Dispatch


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (lap)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

open APFOne.RelativeRecombination (shifted secondKnock original_second_knock_executes)


theorem oneSelf (s : Room) : shiftGrid s s.1.2 = s := rfl

theorem twoSteps (s : Room) (b c : Bool) (F G : JField)
    (e : fieldStep c (fieldStep b F) = G) :
    Executes step ((loose (code s) b).append (loose (code (beat s)) c))
      (shiftGrid s F) (shiftGrid (beat (beat s)) G) := by
  subst G
  exact (executes_append step _ _ _ _).mpr ⟨_,openStep s b F,openStep (beat s) c _⟩

theorem beginBoth (s : Room) (b : Bool) :
    Executes step (before s b) s (midway s b) := by
  have e : fieldStep true (fieldStep b s.1.2) = sixAt b s.1.2 := by cases b <;> rfl
  have a := twoSteps (preset s) b true _ _ e
  exact ⟨_,⟨trivial,rfl⟩,a⟩

theorem endBoth (s : Room) (b : Bool) (r : held (R s)) :
    Executes step (later s b) (midway s b) (z s) := by
  have e : fieldStep true (fieldStep (!b) (sixAt b s.1.2)) = (z s).1.2 := by
    rw [(gridCycle s r).2.1]
    cases b
    · rfl
    · change fly (lap (fly (fly s.1.2))) = _
      rw [FieldGate.commute,FieldGate.commute]
      rfl
  have a := twoSteps (v s) (!b) true _ _ e
  have use (k : Room) (w : Word Fr gTwo gTwo) (q : Room)
      (h : Executes step w q (shiftGrid k k.1.2)) : Executes step w q k := by
    rwa [oneSelf] at h
  exact use (z s) (later s b) (midway s b) a

theorem pairPrice (d e : D) (b c : Bool) :
    charge ((loose d b).append (loose e c)) ⊆ keys := by
  rw [charge_append,openCost,openCost]
  exact Finset.union_subset (cost _) (cost _)

theorem prefixCost (s : Room) (b : Bool) : charge (prefixOf s b) ⊆ keys := by
  rw [prefixOf,charge_append]
  exact Finset.union_subset (Finset.union_subset (wireCost _) (pairPrice _ _ _ _)) (pairPrice _ _ _ _)

end Seeker.Dispatch

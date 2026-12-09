import DispatchPassage
import DispatchContact
import DispatchReturn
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


def shiftGrid (s : Room) (F : JField) := withBook s.1.1 s.2 F
def loose (d : D) (b : Bool) := (guard d).append ((block b).append (.single secondKnock))

theorem openStep (s : Room) (b : Bool) (F : JField) :
    Executes step (loose (code s) b) (shiftGrid s F) (shiftGrid (beat s) (fieldStep b F)) := by
  have a : Executes step (guard (code s)) (shiftGrid s F) (undone (code s) (shiftGrid s F)) :=
    (guardIff _ _ _).mpr ⟨rfl,rfl⟩
  exact (executes_append step _ _ _ _).mpr ⟨_,a,(executes_append step _ _ _ _).mpr
    ⟨_,advances _ _,original_second_knock_executes _⟩⟩

theorem openCost (d : D) (b : Bool) : charge (loose d b) = charge (fragment d) := by
  have k (i : Bool) : charge (block i) = ∅ := by
    cases i
    · exact TicksBeforePair.free
    · exact SourceHandoff.free
  simp only [loose,fragment,charge_append,k]

def before (s : Room) (b : Bool) : Word Fr gTwo gTwo :=
  .cons load ((loose (code (preset s)) b).append (loose (code (u s)) true))
def later (s : Room) (b : Bool) :=
  (loose (code (v s)) (!b)).append (loose (code (w s)) true)
def midway (s : Room) (b : Bool) := shiftGrid (v s) (sixAt b s.1.2)
def prefixOf (s : Room) (b : Bool) := (before s b).append (later s b)


end Seeker.Dispatch

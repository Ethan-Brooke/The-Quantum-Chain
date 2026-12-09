import FieldSignal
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
namespace Seeker.FieldGate


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (lap)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

def together := SourceHandoff.ingress.append SourceHandoff.ingress
def front (b : Bool) := if b then together else JointTicks.ticks
def back (b : Bool) := if b then JointTicks.ticks else together
def point (b : Bool) (s : St gTwo) := withBook s.1.1 s.2 (sixAt b s.1.2)
def merge (s : St gTwo) := withBook s.1.1 s.2 (earlier s.1.2)

theorem commute (F : JField) : lap (fly F) = fly (lap F) := by
  unfold lap fly
  simp only [the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order]

theorem sixExec (b : Bool) (s : St gTwo) :
    Executes step (front b) s (point b s) := by
  cases b <;> exact
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
      _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem rejoin (b : Bool) (s : St gTwo) :
    Executes step (back b) (point b s) (merge s) := by
  have w := sixExec (!b) (point b s)
  have e : point (!b) (point b s) = merge s := by
    cases b
    · rfl
    · change withBook s.1.1 s.2 (fly (lap (fly (fly s.1.2)))) = _
      rw [commute,commute]
      rfl
  rw [e] at w
  cases b <;> exact w

theorem tickPrice (b : Bool) : charge (front b) = ∅ ∧ charge (back b) = ∅ := by
  have eq : charge together = ∅ := by
    rw [together,charge_append,SourceHandoff.free,Finset.union_self]
  cases b
  · exact ⟨JointTicks.free,eq⟩
  · exact ⟨eq,JointTicks.free⟩

theorem midTest (b : Bool) (s : St gTwo) (live : Live s) :
    (runs (writer site) (point b s) ↔ b = true) ∧
    (point b s).1.1 = s.1.1 ∧ (point b s).2 = s.2 :=
  ⟨writerAtSix b s live,rfl,rfl⟩

theorem converge (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : St gTwo) (live : Live s) :
    Executes step JointTicks.run (merge s) (renew s) := by
  have first := (bookedFlight s.1.1 s.2 s.1.2).1
  have all := (cycleServes C hc hr s live).2.1
  obtain ⟨z,go,tail⟩ := (executes_append step pre JointTicks.run s (renew s)).mp all
  have eq : z = merge s := endpoint _ go first
  rwa [eq] at tail

end Seeker.FieldGate

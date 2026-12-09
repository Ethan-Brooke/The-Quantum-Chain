import FieldPath
import FieldContinuation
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

open APFOne.FieldContinuation (Tree answer)

/-- Only a listed-side inspection, no attempt, failure or rollback. -/
def switch : Tree Bool gTwo :=
  .look (fun r => r (dMarksTwo 1)) (.leaf false) (.leaf true)
noncomputable def selected (s : St gTwo) := answer switch (latch s)
def suffix (b : Bool) : Word Fr gTwo gTwo :=
  .cons (sense b) (Control.keeper.append ((front b).append (resumeAt b)))

theorem choice (s : St gTwo) : selected s = signal s := by
  change (if (dMarksTwo 1).val (latch s) then false else true) = signal s
  rw [(display s).2.2.2.2]
  cases signal s <;> rfl

theorem exactSyntax (b : Bool) : path b = Word.cons put (suffix b) := by
  cases b <;> rfl

theorem uniqueRoute (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : St gTwo) (live : Live s) :
    step gTwo gTwo put s (latch s) ∧
    (∀ b, runs (sense b) (latch s) ↔ b = selected s) ∧
    (∀ b, accepted C s b ↔ b = selected s) ∧
    Executes step (suffix (selected s)) (latch s) (finish s) ∧
    InClass C gTwo s ⟨gTwo,Word.cons put (suffix (selected s))⟩ ∧
    (runs (writer site) (cut s) ↔ selected s = true) := by
  rw [choice]
  have go := (actual C hc hr s live).2.2.2.2.2
  rw [exactSyntax] at go
  obtain ⟨_,⟨_,rfl⟩,rest⟩ := go
  refine ⟨⟨trivial,rfl⟩,select s,admittedIff C hc hr s live,rest,?_,(actual C hc hr s live).2.1⟩
  rw [← exactSyntax]
  exact (admittedIff C hc hr s live _).mpr rfl

/-- Any execution of either installed guarded route already determines the mark. -/
theorem noGuess (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : St gTwo) (live : Live s) (b : Bool) (z : St gTwo)
    (go : Executes step (suffix b) (latch s) z) :
    b = signal s ∧ z = finish s := by
  have full : Executes step (path b) s z := by
    rw [exactSyntax]
    exact ⟨_,⟨trivial,rfl⟩,go⟩
  obtain ⟨u,st,r⟩ := (executes_append step (beginAt b) (resumeAt b) s z).mp full
  obtain ⟨rfl,rfl⟩ := (beginIff _ _ _ live).mp st
  exact ⟨rfl,endpoint _ full (actual C hc hr s live).2.2.2.2.2⟩

end Seeker.FieldGate

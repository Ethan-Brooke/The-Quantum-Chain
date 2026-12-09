import DispatchBeat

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


def homePhase (s : Room) := pins s = reference (rightD s)
def u (s : Room) := beat (preset s)
def v (s : Room) := beat (u s)
def w (s : Room) := beat (v s)
def z (s : Room) := beat (w s)

theorem phaseLaw (x : D) :
    let a := reference x
    second (against a x) = pole x ∧ second (against a (J x)) = true ∧
    second (against a (J (J x))) = (!pole x) ∧
    second (against a (J (J (J x)))) = true ∧
    a ≠ reference (J x) ∧ a ≠ reference (J (J x)) ∧ a ≠ reference (J (J (J x))) ∧
    J (J (J (J x))) = x := by
  obtain ⟨i,j⟩ := x
  cases i <;> cases j <;> decide

theorem sequenceOf (s : Room) (r : held (R s)) :
    direction (preset s) = signal s ∧ direction (u s) = true ∧
    direction (v s) = (!signal s) ∧ direction (w s) = true ∧
    homePhase (preset s) ∧ ¬homePhase (u s) ∧ ¬homePhase (v s) ∧ ¬homePhase (w s) ∧
    homePhase (z s) ∧ L (z s) = L s ∧ R (z s) = R s := by
  have a := unchanged (preset s) s (init s).2.2
  have p := (init s).1
  have e : rightD (preset s) = rightD s := congrArg readD a.2
  obtain ⟨l1,r1,t1,p1⟩ := clock (preset s) (a.2.symm ▸ r)
  obtain ⟨l2,r2,t2,p2⟩ := clock (u s) r1
  obtain ⟨l3,r3,t3,p3⟩ := clock (v s) r2
  obtain ⟨l4,r4,t4,p4⟩ := clock (w s) r3
  have a1 : rightD (u s) = J (rightD s) := t1.trans (congrArg J e)
  have a2 : rightD (v s) = J (J (rightD s)) := t2.trans (congrArg J a1)
  have a3 : rightD (w s) = J (J (J (rightD s))) := t3.trans (congrArg J a2)
  obtain ⟨b0,b1,b2,b3,n1,n2,n3,back⟩ := phaseLaw (rightD s)
  have a4 : rightD (z s) = rightD s := (t4.trans (congrArg J a3)).trans back
  have j1 : pins (u s) = reference (rightD s) := p1.trans p
  have j2 : pins (v s) = reference (rightD s) := p2.trans j1
  have j3 : pins (w s) = reference (rightD s) := p3.trans j2
  have j4 : pins (z s) = reference (rightD s) := p4.trans j3
  have b : pole (rightD s) = signal s := Contact.sideBit _ r
  have eq : R (z s) = R s := (Seeker.Core.normal _ r4).symm.trans
    ((congrArg Seeker.RingTest.state a4).trans (Seeker.Core.normal _ r))
  have l : L (z s) = L s := l4.trans (l3.trans (l2.trans (l1.trans a.1)))
  unfold direction code homePhase
  rw [p,e,j1,a1,j2,a2,j3,a3,j4,a4]
  exact ⟨b0.trans b,b1,b2.trans (congrArg Bool.not b),b3,rfl,n1,n2,n3,rfl,l,eq⟩

theorem gridCycle (s : Room) (r : held (R s)) :
    (v s).1.2 = sixAt (signal s) s.1.2 ∧ (z s).1.2 = earlier s.1.2 ∧
    (z s).1.1 = s.1.1 := by
  obtain ⟨b0,b1,b2,b3,_⟩ := sequenceOf s r
  have a : (u s).1.2 = fieldStep (signal s) s.1.2 := by
    rw [u,(grid _).2,b0,(init s).2.1]
  have b : (v s).1.2 = sixAt (signal s) s.1.2 := by
    rw [v,(grid _).2,b1,a]
    cases signal s <;> rfl
  have c : (w s).1.2 = fieldStep (!signal s) (sixAt (signal s) s.1.2) := by
    rw [w,(grid _).2,b2,b]
  refine ⟨b,?_,rfl⟩
  rw [z,(grid _).2,b3,c]
  cases signal s
  · rfl
  · change fly (lap (fly (fly s.1.2))) = _
    rw [FieldGate.commute,FieldGate.commute]
    rfl

end Seeker.Dispatch

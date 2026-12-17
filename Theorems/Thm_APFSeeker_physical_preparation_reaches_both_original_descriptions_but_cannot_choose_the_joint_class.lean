/-
APF Foundation Ledger — private research, Seeker 242
name: APFSeeker_physical_preparation_reaches_both_original_descriptions_but_cannot_choose_the_joint_class
title: The physical preparation really moves the field while the earlier class already decides matching
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord and Seeker 241.
statement: The physical preparation really moves the field while the earlier class already decides matching. The original world and its typed words are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_earlier_physical_class_can_supply_at_most_one_of_the_two_joint_answers
import Theorems.Thm_APFSeeker_the_four_launches_have_exactly_two_physical_classes_already_in_the_spread_packets

set_option autoImplicit false

namespace Seeker.Source242

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond swapJ openAt openSecondAt)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay SideOpen)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Coupling (height)
open Seeker.Fork240 Seeker.Source241

open APFOne.CornerScalar (state)
open Seeker.FieldLap130 (lap)

/-- Different words, different raw fields, same starting physical state. -/
theorem noChoice (C : NNReal) (hc : 1 ≤ C)
    (u v : Word Fr gTwo gTwo) {x y s t : Room}
    (eq : Return.cls C x = Return.cls C y)
    (i j k l : Bool) (a : Executes step u x s) (b : Executes step v y t)
    (es : Return.cls C s = Return.cls C (cross i j))
    (et : Return.cls C t = Return.cls C (cross k l)) :
    Return.cls C s = Return.cls C t := by
  have ok := oneClassAnswer C hc u v eq i j k l a b es et
  exact es.trans (((classes C hc i j k l).mpr ok).trans et.symm)

theorem packetClasses (C : NNReal) (hc : 1 ≤ C) (i j k l : Bool) :
    Return.cls C (prior (cross i j)) = Return.cls C (prior (cross k l)) ↔
      (i = j ↔ k = l) := by
  constructor
  · intro eq
    obtain ⟨_,a,es⟩ := focus C (cross i j)
    obtain ⟨_,b,et⟩ := focus C (cross k l)
    exact oneClassAnswer C hc _ _ eq i j k l a b es et
  · intro same
    have alt : (i = k ∧ j = l) ∨ ((!i) = k ∧ (!j) = l) := by
      revert same
      cases i <;> cases j <;> cases k <;> cases l <;> decide
    rcases alt with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (reflectedPrior C i j).symm

theorem distinctCut (C : NNReal) (hc : 1 ≤ C) (i j k l : Bool) :
    Return.cls C (prior (cross i j)) ≠ Return.cls C (cross k l) := by
  intro eq
  have endEdge := (edges C hc i j (focus C (cross i j)).2.2).2.2
  have startEdge := (edges C hc k l eq).2.2
  have atZero : edge 0 (LoadedInlet.fly (prior (cross i j)).1.2) := by
    change edge 0 (LoadedInlet.fly (packet (cross i j).1.2))
    rw [deliver]
    exact endEdge
  have atThree := retreat 1 (retreat 2 (retreat 0 atZero))
  have impossible := uniqueEdge startEdge atThree
  omega

/-- One actual preparation is a representative for both original descriptions.
Its entire service is priced from before the three ticks. -/
theorem sameTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i : Bool) :
    let x := prior (start i)
    let y := state (8,0) (start i)
    let w := (lap false).append Coupling.trial
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    Return.cls C x ≠ Return.cls C y ∧ charge (lap false) = ∅ ∧
    Executes step (lap false) x y ∧
    (∀ j k, Return.cls C y = Return.cls C (cross j k) ↔ j = k) ∧
    reaches C hr y ∧ InClass C gTwo x ⟨gTwo,w⟩ ∧ history C hr x w (ready y) keys 3 := by
  intro x y w
  obtain ⟨mem,proto,id,cost,run,eq,reached,adm,paid⟩ := named242 C hc hr i
  have he : Return.cls C y = Return.cls C (cross i i) := by rw [originalFactor]; exact eq
  refine ⟨mem,proto,id,?_,cost,run,?_,reached,adm,paid⟩
  · rw [he]
    unfold x
    rw [← originalFactor]
    exact distinctCut C hc i i i i
  · intro j k
    rw [he,classes C hc]
    simp

end Seeker.Source242

/-
APF Foundation Ledger — private research, Seeker 309
name: APFSeeker_two_real_knocks_at_each_source_ring_leave_disjoint_companions_and_reverse_one_paid_test
title: The actual half-turn separates cell four and the exchanged test succeeds at the original price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097, 308 and the E4 half turn.
statement: The actual half-turn separates cell four and the exchanged test succeeds at the original price. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_changing_only_the_second_source_ring_leaves_the_same_complete_raw_output_after_the_four_knocks
import Theorems.Thm_APFSeeker_the_two_actual_knocks_preserve_the_held_boundary_but_change_the_fixed_paid_answer

set_option autoImplicit false

namespace Seeker.Persistence309
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Service097 (LocalWord)
open Seeker.Held094 (setWord94 setMemory94)
open Seeker.Families090 (cellTest90)
open Seeker.RingTest (state)
open Seeker.Five097
open Seeker.Groups097 (entry97 members97 phaseClass97 exactClass97 total97 companions97)
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Note156 (numbers)
open Seeker.Persistence308
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Held094 (bits94 memory94)

theorem noSharedDirection (x y : D) (hx : group97 x = false) :
    ∀ p ∈ numbers (family97 x y), ∀ q ∈ numbers (family97 x (rev y)),
      ∀ k : GaussianInt, k • p ≠ q := by
  obtain ⟨u,v,eq,dis⟩ := signLoss x y
  rcases companionChoice x y u v (jointOfRelation _ _ _ _ eq) dis with
      ⟨hu,hv⟩ | ⟨_,hu,hv⟩
  · rw [hu,hv] at eq
    have diff : ∀ i j : D, group97 i = false →
        relationCode i j ≠ relationCode (rev i) j := by decide +kernel
    exact (diff x y hx eq).elim
  · rw [hu,hv] at dis
    exact dis

theorem companionTrial (x y : D) (t : Bool) (hx : group97 x = false) :
    let X := turn t x
    let Y := turn t y
    let Z := turn t (rev y)
    joint97 X Y = joint97 X Z ∧
    (∀ p ∈ numbers (family97 X Y), ∀ q ∈ numbers (family97 X Z),
      ∀ k : GaussianInt, k • p ≠ q) ∧
    flatWrite (destination x y t) = flatWrite (destination x (rev y) t) ∧
    flatFinish (destination x y t) = flatFinish (destination x (rev y) t) := by
  intro X Y Z
  have g := (selectors t x).trans hx
  have eq := forgottenRaw x y (rev y) t
  have change : Z = rev Y := by cases t <;> rfl
  refine ⟨(phaseClass97 ..).mpr ⟨rfl,Or.inl g⟩,?_,congrArg flatWrite eq,congrArg flatFinish eq⟩
  rw [change]
  exact noSharedDirection X Y g

theorem comparison (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) :
    let s := start site e m
    let yes := (ordinary b a false).append (cellTest90 4)
    let no := (ordinary b a true).append (cellTest90 4)
    let other := (ordinary b a true).append (cellTest90 3)
    joint97 b a = joint97 d c ∧ (∀ p, entry97 d c p = -entry97 b a p) ∧
    InClass C gTwo s ⟨gTwo,yes⟩ ∧ ¬ InClass C gTwo s ⟨gTwo,no⟩ ∧
    InClass C gTwo s ⟨gTwo,other⟩ ∧
    (∃ z, Executes step yes s z ∧ satisfies C hr z) ∧
    (∃ z, Executes step other s z ∧ satisfies C hr z) ∧
    charge yes = keys ∧ charge other = keys ∧
    (∀ ε, bill86 ε yes = 3*ε) ∧ (∀ ε, bill86 ε other = 3*ε) := by
  intro s yes no other
  have f : value ((destination b a false).2 4) = true :=
    (destValues b a false rfl rfl 4).trans rfl
  have g : value ((destination b a true).2 3) = true :=
    (destValues b a true rfl rfl 3).trans rfl
  obtain ⟨cost,price,pos,works⟩ := ordinaryProbe C hc hr e m b a false 4
  obtain ⟨cost',price',pos',works'⟩ := ordinaryProbe C hc hr e m b a true 3
  obtain ⟨z,run,task,_⟩ := works f
  obtain ⟨z',run',task',_⟩ := works' g
  have neg : ¬ InClass C gTwo s ⟨gTwo,no⟩ :=
    fun h => ((fixedAnswer C hc hr e m b a rfl rfl).1.mp h) (pos.mpr f)
  exact ⟨(sameClassDifferentFuture C hc hr e m b a rfl).2.1,negatives b a rfl,
    pos.mpr f,neg,pos'.mpr g,⟨z,run,task⟩,⟨z',run',task'⟩,cost,cost',price,price'⟩

end Seeker.Persistence309

/-
APF Foundation Ledger — private research, Seeker 220
name: APFSeeker_the_native_wire_realizes_the_permutation_and_the_second_output_is_testable
title: The original pulse acts by the swap on the four held settings and has a native distinguishing test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original two modulators, rows 1572 and 2279.
statement: The original pulse acts by the swap on the four held settings and has a native distinguishing test. The scope is the indicated typed action and observation family.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_native_wire_has_empty_standalone_cost_and_preserves_every_recorded_side
import Theorems.Thm_APFSeeker_two_opposite_pairs_of_held_contexts_separate_under_one_reversible_permutation

set_option autoImplicit false

namespace Seeker.Fiber220

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings Seeker.Held094
open Seeker.Domain089 (context89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)

/-- Each member starts with both rings settled. -/
theorem initial (a x : Bool) :
    context89 (mem a x) = ![member a x, cell false false] := by
  have h := decode94 (member a x) (cell false false)
  funext k
  fin_cases k
  · exact h.1
  · exact h.2

/-- This computes the actual wire, including the off-list input. -/
theorem switched (a x : Bool) :
    context89 (change (mem a x)) = ![cell x a, cell false false] := by
  funext k
  fin_cases k
  · change readsCell (firstOf (change (mem a x))) = cell x a
    apply Prod.ext
    · cases a <;> cases x <;> rfl
    · funext i
      fin_cases i <;> cases a <;> cases x <;> rfl
  · change readsCell (secondOf (change (mem a x))) = _
    rw [secondFixed]
    exact (decode94 (member a x) (cell false false)).2

theorem settled (a x : Bool) (k : Fin 2) :
    held (context89 (mem a x) k) ∧ held (context89 (change (mem a x)) k) := by
  have h (u v : Bool) : held ((![cell u v, cell false false] : CtxN 2) k) := by
    have e : k = 0 ∨ k = 1 := by omega
    rcases e with e | e
    · rw [e]
      exact cellHeld u v
    · rw [e]
      exact cellHeld false false
  exact ⟨(congrArg (fun z : CtxN 2 => held (z k)) (initial a x)).mpr
    (h x (if a then x else !x)),
    (congrArg (fun z : CtxN 2 => held (z k)) (switched a x)).mpr (h x a)⟩

theorem firstOut (a x y z : Bool) :
    waysN (context89 (change (mem a x))) (0,y,z) =
    (if x = y ∧ a = z then 1 else 0) := by
  cases a <;> cases x <;> cases y <;> cases z <;> rfl

theorem secondOut (a x y z : Bool) :
    waysN (context89 (change (mem a x))) (1,y,z) =
    (if false = y ∧ false = z then 1 else 0) := by
  cases y <;> cases z <;> rfl

theorem memberAction (a x : Bool) :
    waysN (context89 (change (mem a x))) = action (waysN (context89 (mem a x))) := by
  funext ⟨i,y,z⟩
  have e : i = 0 ∨ i = 1 := by omega
  rcases e with rfl | rfl
  · rw [firstOut]
    cases y
    · change _ = waysN (context89 (mem a x)) (0,false,!z)
      rw [firstWays]
      cases a <;> cases x <;> cases z <;> decide
    · change _ = waysN (context89 (mem a x)) (0,true,z)
      rw [firstWays]
      cases a <;> cases x <;> cases z <;> decide
  · rw [secondOut]
    exact (secondWays a x (y,z)).symm

theorem familyAction (a : Bool) : tallyN (outPair a) = action (tallyN (pair a)) := by
  have two (c d : CtxN 2) : tallyN [c,d] = waysN c + waysN d := by
    simp only [tallyN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  refine (two (context89 (change (mem a false))) (context89 (change (mem a true)))).trans (Eq.trans (congrArg₂ (· + ·) (memberAction a false)
    (memberAction a true)) ?_)
  exact (congrArg action (two (context89 (mem a false)) (context89 (mem a true)))).symm

theorem obstruction :
    numN (tallyN (pair true)) = numN (tallyN (pair false)) ∧
    numN (tallyN (outPair true)) ≠ numN (tallyN (outPair false)) := by
  refine ⟨oneNumber, fun e => splits ?_⟩
  exact (congrArg numN (familyAction true)).symm.trans
    (e.trans (congrArg numN (familyAction false)))

theorem atEight (a x : Bool) : value ((change (mem a x)).2 8) = a := by
  cases a <;> cases x <;> rfl

/-- The actual cell probe is a wire followed by the native positive guard. -/
theorem probe (a x : Bool) (s : Room) :
    (∃ z, Executes step test (cut a x s) z) ↔ a = true := by
  constructor
  · rintro ⟨z,y,hy,v,hv,_⟩
    have e := hy.2
    have g := hv.1
    subst y
    exact (atEight a x).symm.trans g
  · intro h
    let v : Room := (s.1,runWire twoModulators.dims (APFMark.Words.bringIn twoModulators 8)
      (change (mem a x)))
    exact ⟨v,v,⟨trivial,rfl⟩,v,⟨(atEight a x).trans h,rfl⟩,rfl⟩

theorem testCost : charge test ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0)
    (.wire twoModulators (APFMark.Words.bringIn twoModulators 8))) ∪
    ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
  rw [Finset.union_empty]
  apply Finset.union_subset (Seeker.Dispatch.wireCost (APFMark.Words.bringIn twoModulators 8))
  intro v hv
  obtain ⟨i,hi,_⟩ := Finset.mem_map.mp hv
  exact (Finset.notMem_empty i hi).elim

end Seeker.Fiber220

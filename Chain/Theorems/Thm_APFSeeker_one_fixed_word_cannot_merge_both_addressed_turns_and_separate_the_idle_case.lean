/-
APF Foundation Ledger — private research, Seeker 233
name: APFSeeker_one_fixed_word_cannot_merge_both_addressed_turns_and_separate_the_idle_case
title: No common executed word can identify the two raw turns and preserve their product against no turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 569, K4 row 2272 and Seeker 232.
statement: No common executed word can identify the two raw turns and preserve their product against no turn.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Theorems.Thm_APFSeeker_agreement_in_three_rooms_survives_each_raw_constructor_and_wire

set_option autoImplicit false

namespace Seeker.Keep233

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232

open APFMark.Wired (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part
  a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part)

theorem startTriangle (s : Room) : triangle (after 0 s) (after 1 s) s := by
  have p := (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part s.2).2
  have q := (a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part s.2).2
  have left (i : Fin 9) :
      pin ((firstOf (after 0 s).2).2 i) ((firstOf (after 1 s).2).2 i) ((firstOf s.2).2 i) := by
    intro e
    exact (congrArg (fun v => v.2 i) q).symm.trans e.symm
  have right (i : Fin 9) :
      pin ((secondOf (after 0 s).2).2 i) ((secondOf (after 1 s).2).2 i) ((secondOf s.2).2 i) :=
    fun _ => (congrArg (fun v => v.2 i) p).symm
  refine ⟨rfl,rfl,fun i _ => ?_,?_⟩
  · exact (congrFun (APFSib.OriginalReEntry.each_knock_keeps_the_own_cells s.2).1 i).symm
  · intro j
    fin_cases j
    · exact left 0
    · exact left 1
    · exact left 2
    · exact left 3
    · exact left 4
    · exact left 5
    · exact left 6
    · exact left 7
    · exact left 8
    · exact right 0
    · exact right 1
    · exact right 2
    · exact right 3
    · exact right 4
    · exact right 5
    · exact right 6
    · exact right 7
    · exact right 8

theorem equalTurns (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    reading (after 0 s) = reading (after 1 s) ∧ reading s ≠ reading (after 0 s) ∧
    num (after 0 s).2 0 ≠ num (after 1 s).2 0 ∧ num (after 0 s).2 1 ≠ num (after 1 s).2 1 := by
  obtain ⟨p,q⟩ := pairAction s.2 h
  have v : reading (after 0 s) = reading (after 1 s) ∧ reading s ≠ reading (after 0 s) := by
    unfold reading after
    simp only [p,q]
    rw [joint,parts,parts]
    cases (context89 s.2 0).2 3 <;> cases (context89 s.2 0).2 7 <;>
      cases (context89 s.2 1).2 3 <;> cases (context89 s.2 1).2 7 <;> decide
  refine ⟨v.1,v.2,?_⟩
  obtain ⟨_,a,b⟩ := TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ (h 0)
  obtain ⟨_,c,d⟩ := TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ (h 1)
  simp only [after,parts,contextAction]
  simp [knockAtCtx,a,b,c,d]
  cases (context89 s.2 0).2 3 <;> cases (context89 s.2 0).2 7 <;>
    cases (context89 s.2 1).2 3 <;> cases (context89 s.2 1).2 7 <;> decide

theorem rawCollapse {t : Ctx} (s : Room) (w : Word Fr gTwo t) (a b c : St t)
    (p : Executes step w (after 0 s) a) (q : Executes step w (after 1 s) b)
    (r : Executes step w s c) (eq : a = b) : c = a := by
  subst b
  exact coincide (common w _ _ _ _ _ _ (startTriangle s) p q r)

theorem impossible {t : Ctx} (s : Room) (h : ∀ j, held (context89 s.2 j))
    (w : Word Fr gTwo t) (a b c : St t)
    (p : Executes step w (after 0 s) a) (q : Executes step w (after 1 s) b)
    (r : Executes step w s c) (D : St t → GaussianInt)
    (da : D a = reading (after 0 s)) (dc : D c = reading s) : a ≠ b := by
  intro e
  exact (equalTurns s h).2.1 (dc.symm.trans ((congrArg D (rawCollapse s w a b c p q r e)).trans da))

end Seeker.Keep233

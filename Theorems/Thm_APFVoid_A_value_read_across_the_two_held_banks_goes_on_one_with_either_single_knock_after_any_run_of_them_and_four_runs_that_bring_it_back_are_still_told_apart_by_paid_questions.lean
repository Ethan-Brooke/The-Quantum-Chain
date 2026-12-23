/-
name: APFVoid_A_value_read_across_the_two_held_banks_goes_on_one_with_either_single_knock_after_any_run_of_them_and_four_runs_that_bring_it_back_are_still_told_apart_by_paid_questions
title: A value read across the two held banks goes on one with either single knock after any run of them, and four runs that bring it back are still told apart by paid questions
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 041, what a single occupants re-entry decides on 096 (Closet void/reentry-096), 23 December 2026, 15:25. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. movement, start, stays, question, lives, compare: the sum of the two phases and one, with no meeting between the knocks.
 2. returned, first, residual: every value that goes on so comes back on four runs, and a paid question names which.
note: The value is a choice of what to read. That a ring is held there is not shown, and the two banks still tell the members. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_RunsOfTheTwoSingleKnocksAndAValueReadAcrossBothBanks
import Theorems.Thm_APFVoid_On_two_held_banks_the_usual_sign_changes_at_every_common_knock_and_the_mirror_never_does_and_a_sign_that_must_change_at_each_is_one_that_either_single_knock_changes_alike
import Definitions.Def_APFVoid_AQuestionOfTheTwoPhasesAskedAtTheEndAndTheMirrorSign

set_option autoImplicit false

noncomputable section

namespace Astra.Between096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Knock132 (nativeWord after)

open Seeker.Prepare150 (advance)

open TwoInputs096 (Pair Phase)

open EmissionMultiplicity (source W)

open Banks096 (held)

open ReadTurn096 (read askFor fromHeld)

open NativeGuard096 (law fee)

theorem movement (s : Room) (p : Pair) (k : held s p) (i : Fin 2) :
    held (after i s) (push i p) := by
  fin_cases i
  · exact ⟨advance 0 s _ k.1,(Seeker.Frame194.keepOther s 1 0 (by decide)).trans k.2⟩
  · exact ⟨(Seeker.Frame194.keepOther s 0 1 (by decide)).trans k.1,advance 1 s _ k.2⟩

variable {w : W} {s : Room} {p : Pair}

theorem start (p : Pair) : Start (Banks096.trial p 0) (Banks096.bank p 0) p :=
  let h := Banks096.turns p 0
  ⟨h.1,h.2.1,h.2.2.2⟩

theorem stays (h : Start w s p) (l : List (Fin 2)) :
    Start (route w l) (state s l) (shift p l) := by
  induction l with
  | nil => exact h
  | cons i is ih =>
    refine ⟨(executes_append step _ _ _ _).mpr
      ⟨_,ih.1,Seeker.Knock132.nativeRuns _ _⟩,?_,movement _ _ ih.2.2 i⟩
    rw [route,charge_append,ih.2.1,Finset.union_eq_left.mpr (Banks096.oneFee i)]

theorem question (h : Start w s p) (f : Pair → Bool) (C : NNReal) :
    InClass C gTwo source ⟨gTwo,w.append (askFor f true)⟩ ↔ f p=true ∧ 3≤cap C gTwo := by
  have e := fromHeld _ _ h.2.2
  have cost : charge (w.append (askFor f true))=keys := by
    rw [askFor,charge_append,h.2.1,Finset.union_eq_left.mpr (fee _ _)]
  rw [Banks096.price cost]
  apply and_congr_left; intro _
  constructor
  · rintro ⟨_,hh⟩
    obtain ⟨t,past,k⟩ := (executes_append step _ _ _ _).mp hh
    rw [(Seeker.Pair083.reached83 _ past).symm.trans (Seeker.Pair083.reached83 _ h.1)] at k
    have r : (f (read s)==true)=true := ((law _ _ _ _).mp k).1
    rwa [e,beq_iff_eq] at r
  · intro k
    refine ⟨_,(executes_append step _ _ _ _).mpr ⟨_,h.1,(law _ _ _ _).mpr ⟨?_,rfl⟩⟩⟩
    change (f (read s)==true)=true
    rw [e,k,beq_self_eq_true]

theorem lives (h : Start w s p) : Advances s joint := by
  intro l i
  have k := (stays h l).2.2
  rw [joint,joint,fromHeld _ _ (movement _ _ k i),fromHeld _ _ k]
  fin_cases i <;> simp [push,SharedGate096.phase] <;> abel

theorem compare (h : Start w s p) (l : List (Fin 2)) (v : Phase) (C : NNReal) :
    InClass C gTwo source ⟨gTwo,(route w l).append
      (askFor (fun q => SharedGate096.phase q == v) true)⟩ ↔
       joint (state s l)=v ∧ 3≤cap C gTwo := by
  have k := stays h l
  rw [question k,joint,fromHeld _ _ k.2.2,beq_iff_eq]

theorem returned (J : Room → Phase) (a : Advances s J) (i : Phase) :
    J (state s (leg i))=J s := by
  have k (l : List (Fin 2)) (j : Fin 2) :
      J (state s (j::l))=J (state s l)+1 := a l j
  have four (x : Phase) : x+1+1+1+1=x := by fin_cases x <;> rfl
  fin_cases i <;> simp [leg,k] <;> exact four _

theorem first (p : Pair) (i : Phase) : (shift p (leg i)).1=p.1+i := by
  rcases p with ⟨x,y⟩
  fin_cases i <;> fin_cases x <;> fin_cases y <;> decide +kernel

/-- Every putative advancing value returns on four histories which remain
    pairwise distinguishable by original paid questions. -/
theorem residual (h : Start w s p) (J : Room → Phase) (a : Advances s J)
    (C : NNReal) (ok : 3≤cap C gTwo) (i j : Phase) :
    J (state s (leg i))=J (state s (leg j)) ∧
    (InClass C gTwo source ⟨gTwo,(route w (leg i)).append
      (askFor (fun q => q.1 == p.1+j) true)⟩ ↔ i=j) := by
  refine ⟨(returned J a i).trans (returned J a j).symm,?_⟩
  rw [question (stays h _),first,beq_iff_eq,and_iff_left ok,add_right_inj]

end Astra.Between096

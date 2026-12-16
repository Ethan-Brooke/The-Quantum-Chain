/-
APF Foundation Ledger — private research, Seeker 205
name: APFSeeker_the_two_balanced_splits_give_one_whole_room_and_the_other_answer_has_a_distinct_continuation
title: Whole room equality and agreement of all paid suffix answers coincide with equality of the original relay sum
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 204, Paper 6 two-way rule, the original aligned service and Sib's relay split.
statement: Whole room equality and agreement of all paid suffix answers coincide with equality of the original relay sum. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_original_launches_keep_the_full_serving_task_through_the_common_midpoint_word_and_the_hub_test

set_option autoImplicit false

namespace Seeker.Joint205

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204

theorem sameRecords (b d : Option Bool) :
    (finishAt (near b)).1.1 = (finishAt (near d)).1.1 ∧
    (finishAt (near b)).2 = (finishAt (near d)).2 ∧
    charge (collect b) = charge (collect d) := by
  rw [(throughCost b).1,(throughCost d).1]
  exact ⟨rfl,rfl,rfl⟩

theorem raw (b d : Option Bool) : finishAt (near b) = finishAt (near d) ↔ near b = near d := by
  constructor
  · intro h
    have e := congrArg (fun x : Room => x.1.2 hub hub) h
    change returned (near b) hub hub = returned (near d) hub hub at e
    rw [(returnedSquare b).1,(returnedSquare d).1] at e
    have k := congrArg (fun x : Joint2 => x.1.r) e
    change near b - 64 = near d - 64 at k
    omega
  · intro e; rw [e]

theorem summed (b d : Option Bool) :
    finishAt (near b) = finishAt (near d) ↔
    APFSib.Undoing.famSum [(members (wave b)).1,(members (wave b)).2] =
    APFSib.Undoing.famSum [(members (wave d)).1,(members (wave d)).2] := by
  rw [raw,incoming,incoming,actualSum,actualSum]
  constructor
  · intro h; rw [h]
  · intro h
    have k := congrArg Num4.y h
    exact k

theorem disjoint (f : Room → Num4) :
    ¬ ∀ b : Bool, f (finishAt (near (some b))) = (members (wave (some b))).1 ∨
      f (finishAt (near (some b))) = (members (wave (some b))).2 := by
  intro h
  have a := h false
  have c := h true
  rw [splits.2.2] at a
  rw [splits.2.1] at c
  simp only [near,Option.isSome,if_true] at a c
  rcases a with a|a <;> rw [a] at c <;> exact absurd c (by decide)

theorem twoClasses (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (fit : 9 ≤ cap C gTwo) (s : Bool) (b d : Option Bool) :
    (∀ (k : Ctx) (w : Word Fr gTwo k),
      InClass C gTwo (launch s) ⟨k,(collect b).append w⟩ ↔
      InClass C gTwo (launch s) ⟨k,(collect d).append w⟩) ↔
      finishAt (near b) = finishAt (near d) := by
  constructor
  · intro h
    have t : InClass C gTwo (launch s) ⟨gTwo,checkResult b⟩ ↔
        InClass C gTwo (launch s) ⟨gTwo,checkResult d⟩ := h _ detect
    rw [testClass C hc hr,testClass C hc hr,and_iff_left fit,and_iff_left fit] at t
    rw [raw]
    revert t
    rcases b with _|(_|_) <;> rcases d with _|(_|_) <;> decide
  · intro eq k w
    have h := (exactOriginal C hc hr s).2.1.1
    have p := Seeker.Close124.fitsAfter C _ (fullRun b h) w
    have q := Seeker.Close124.fitsAfter C _ (fullRun d h) w
    rw [(throughCost b).1,eq] at p
    rw [(throughCost d).1] at q
    exact p.trans q.symm

theorem jointProfiles (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (fit : 9 ≤ cap C gTwo) (s : Bool) (b d : Option Bool) :
    (∀ (k : Ctx) (w : Word Fr gTwo k),
      InClass C gTwo (launch s) ⟨k,(collect b).append w⟩ ↔
      InClass C gTwo (launch s) ⟨k,(collect d).append w⟩) ↔
    APFSib.Undoing.famSum [(members (wave b)).1,(members (wave b)).2] =
    APFSib.Undoing.famSum [(members (wave d)).1,(members (wave d)).2] :=
  (twoClasses C hc hr fit s b d).trans (summed b d)

end Seeker.Joint205

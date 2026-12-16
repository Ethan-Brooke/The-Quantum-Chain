/-
APF Foundation Ledger — private research, Seeker 191
name: APFSeeker_the_original_and_wider_words_lose_the_opposite_preparations_at_different_times
title: The exact loss of the opposite preparations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: A returning first-sign test separates the B01 classes before loss. After loss the two continuations agree under every typed suffix at the full spent budget.
statement: On the same two prepared rooms, the original update retains the distinction for fewer than four low ticks following a single high. The wider update retains it for fewer than two.
-/
import Theorems.Thm_APFSeeker_equal_ring_endings_on_the_served_trial_agree_for_every_paid_continuation

set_option autoImplicit false

namespace Seeker.Withdraw191

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open APFMark.Inside (twoModulators Wire)
open APFMark.Wired
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)

open Seeker.Origin188 (Gates answer op run turn)
open Seeker.Split150 (feedback)

open APFSib.EightMarks (Net HalfTurn inputAt e4Net valueOf)

open Seeker.Origin188 (probeAt prefixAt result commands inspect)
open Seeker.Source190 (predict ordinary drawing possible Row)


open Seeker.Sign189 (finish words travel)

theorem separates (C : NNReal) (hr : Respects C) (b : Bool)
    (w v : LocalWord) (s t : Room) (a : Complete C hr b w s) (d : Complete C hr b v t)
    (on : (context89 s.2 0).2 3 = true) (dark : (context89 t.2 0).2 3 = false) :
    Complete C hr b (w.append inspect) s ∧ charge (v.append inspect) = keys ∧
    ¬ InClass C gTwo (launch b) ⟨gTwo,v.append inspect⟩ ∧ cls C s ≠ cls C t := by
  have yes := (Cells151.completeRead C hr b w s a (.inr (j 0 3))).2.1
    ((Timed150.rawGate 0 3 s).trans on)
  obtain ⟨ok,_,pay⟩ := Cells151.completeRead C hr b v t d (.inr (j 0 3))
  have no : ¬ InClass C gTwo (launch b) ⟨gTwo,v.append inspect⟩ :=
    fun h => Bool.false_ne_true (((Timed150.rawGate 0 3 t).trans dark).symm.trans (ok.mp h))
  refine ⟨yes,pay,no,fun eq => no ?_⟩
  exact ((sameFuture C hr b w v s t a d eq).2.2.2.2 ⟨gTwo,inspect⟩).mp yes.2.1

theorem originalWindow (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (done : Complete C hr b w s)
    (lit : ∀ i, value (s.2.1 i) = true) (hp : atPhase 0 s 0) (k : ℕ) :
    let u := pulse k
    let a := w.append (commands u)
    let d := (w.append (commands oppositeStart)).append (commands u)
    let x := result s u
    let y := result (result s oppositeStart) u
    Complete C hr b a x ∧ Complete C hr b d y ∧
    (k < 4 → Complete C hr b (a.append inspect) x ∧ charge (d.append inspect) = keys ∧
      ¬ InClass C gTwo (launch b) ⟨gTwo,d.append inspect⟩ ∧ cls C x ≠ cls C y) ∧
    (4 ≤ k → joined C hr b a d x y) := by
  obtain ⟨p,l,e,_⟩ := prepare C hr b w s done lit hp
  obtain ⟨a,_,x,_⟩ := Origin188.extend C hr b w s (eight 0) (pulse k) done lit hp
  obtain ⟨d,_,y,_⟩ := Origin188.extend C hr b _ _ (eight 2) (pulse k) p l e
  refine ⟨a,d,fun hk => separates C hr b _ _ _ _ a d ?_ ?_,fun hk =>
    joinOriginal C hr b w s done lit hp _ ?_⟩
  · rw [x]
    interval_cases k <;> decide +kernel
  · rw [y]
    interval_cases k <;> decide +kernel
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
    have first : run (eight 0) (pulse 4) = run (eight 2) (pulse 4) := by decide +kernel
    have eq : pulse (4+i) = pulse 4 ++ waitLow i := by
      simp only [pulse,waitLow,List.replicate_add,List.cons_append]
    rw [eq,run,run,List.foldl_append,List.foldl_append]
    exact congrArg (fun z => run z (waitLow i)) first

theorem wideWindow (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (done : Complete C hr b w s)
    (lit : ∀ i, value (s.2.1 i) = true) (hp : atPhase 0 s 0) (k : ℕ) :
    let u := pulse k
    let a := w.append (words u)
    let d := (w.append (commands oppositeStart)).append (words u)
    let x := finish s u
    let y := finish (result s oppositeStart) u
    Complete C hr b a x ∧ Complete C hr b d y ∧
    (k < 2 → Complete C hr b (a.append inspect) x ∧ charge (d.append inspect) = keys ∧
      ¬ InClass C gTwo (launch b) ⟨gTwo,d.append inspect⟩ ∧ cls C x ≠ cls C y) ∧
    (2 ≤ k → joined C hr b a d x y) := by
  obtain ⟨p,l,e,_⟩ := prepare C hr b w s done lit hp
  obtain ⟨a,_,x,_⟩ := Sign189.extend C hr b w s (eight 0) (pulse k) done lit hp
  obtain ⟨d,_,y,_⟩ := Sign189.extend C hr b _ _ (eight 2) (pulse k) p l e
  refine ⟨a,d,fun hk => separates C hr b _ _ _ _ a d ?_ ?_,fun hk =>
    joinWide C hr b w s done lit hp _ ?_⟩
  · rw [x]
    interval_cases k <;> decide +kernel
  · rw [y]
    interval_cases k <;> decide +kernel
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
    have first : travel (eight 0) (pulse 2) = travel (eight 2) (pulse 2) := by decide +kernel
    have eq : pulse (2+i) = pulse 2 ++ waitLow i := by
      simp only [pulse,waitLow,List.replicate_add,List.cons_append]
    rw [eq,travel,travel,List.foldl_append,List.foldl_append]
    exact congrArg (fun z => travel z (waitLow i)) first

end Seeker.Withdraw191

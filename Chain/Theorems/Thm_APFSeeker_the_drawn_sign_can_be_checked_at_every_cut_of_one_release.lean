/-
APF Foundation Ledger — private research, Seeker 191
name: APFSeeker_the_drawn_sign_can_be_checked_at_every_cut_of_one_release
title: The drawn sign can be checked at every cut of one release
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Repeated uses of the existing positive test. Each successful read restores the actual room.
statement: The release and successive positive inspections all execute along a single word with the same endpoints as the unobserved evolution.
-/
import Definitions.Def_APFSeeker_TheReleaseOfASustainedInputOnTheServedRing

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


theorem saw (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (x : Gates) (k : ℕ)
    (done : Complete C hr b w s) (lit : ∀ i, value (s.2.1 i) = true)
    (start : context89 s.2 0 = (false,x))
    (positive : ∀ i ≤ k, run x (waitLow i) 3 = true) :
    Complete C hr b (observe w k) (result s (waitLow k)) := by
  induction k with
  | zero =>
    have on : Cells151.bit s (.inr (j 0 3)) = true :=
      (Timed150.rawGate 0 3 _).trans ((congrFun (congrArg Prod.snd start) 3).trans
        (positive 0 le_rfl))
    exact (Cells151.completeRead C hr b _ _ done _).2.1 on
  | succ k ih =>
    have prev := ih (fun i h => positive i (Nat.le_succ_of_le h))
    obtain ⟨_,lit',h,_⟩ := Origin188.extend C hr b _ _ _ (waitLow k) done lit start
    obtain ⟨stage,_,e,_⟩ := Origin188.extend C hr b _ _ _ [0] prev lit' h
    have one : waitLow (k+1) = waitLow k ++ [0] := by
      simp [waitLow,List.replicate_succ']
    have on := positive (k+1) le_rfl
    rw [one,run,List.foldl_append] at on
    have hit : Cells151.bit (result (result s (waitLow k)) [0]) (.inr (j 0 3)) = true :=
      (Timed150.rawGate 0 3 _).trans ((congrFun (congrArg Prod.snd e) 3).trans on)
    rw [one,result,List.foldl_append]
    exact (Cells151.completeRead C hr b _ _ stage _).2.1 hit

theorem firstFour :
    (∀ i ≤ 3, run (expected 0 1) (waitLow i) 3 = true) ∧
    run (expected 0 1) (waitLow 4) 3 = false ∧
    run (expected 0 2) (waitLow 2) 3 = true ∧
    (expected 0 3) 3 = true ∧ run (expected 0 3) (waitLow 2) 3 = false := by
  constructor
  · intro i hi
    interval_cases i <;> decide +kernel
  · decide +kernel

end Seeker.Withdraw191

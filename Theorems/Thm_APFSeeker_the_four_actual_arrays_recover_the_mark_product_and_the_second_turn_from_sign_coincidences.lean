/-
APF Foundation Ledger — private research, Seeker 246
name: APFSeeker_the_four_actual_arrays_recover_the_mark_product_and_the_second_turn_from_sign_coincidences
title: Two tested arrays determine all four numerical entries for a two knock input
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 Q4C, K4 row 2272, Seeker 231 and 245, records 196, 198 and 214.
statement: Two tested arrays determine all four numerical entries for a two knock input. Original world supplied. Comparisons on the declared cuts only.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ReadingFourCornersFromTwoObservedArraysAndTheirOrder
import Theorems.Thm_APFSeeker_the_change_of_one_raw_row_passes_the_three_tests_and_the_sum_fails_on_every_held_pair

set_option autoImplicit false

namespace Seeker.Read246

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFMark.Inside (signZ)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord)
open APFSib.JointSheets
open Seeker.Sheet222 (joint)
open Seeker.Test231 (twice testWord checked finish nextCut lastCut)
open Seeker.Homes223 (toJ toN)

theorem decode (x y : D) :
    unpack (sheet x y) (twice (sheet x y)) = toJ (pairRead x y) ∧
    unpack (sheet x y) (twice (sheet x y)) =
      APFTwoG.TwoWays.pairOf (toN (Raw243.headings x y)) (toN (Raw243.headings (RingTest.rev x) y)) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> exact ⟨rfl,rfl⟩

theorem shown (u z : Room) (h : stable u) (e : Executes step twiceHere u z) :
    joint z.2 = sheet (view u).1 (view u).2.1 ∧
    pairOf (native u.2) (native z.2) = pairRead (view u).1 (view u).2.1 := by
  obtain ⟨t,k,_,_,v,g⟩ := twoRun u h
  have same := (First224.separate _ e k).1 rfl
  rw [same]
  refine ⟨?_,g⟩
  have a : joint t.2 = pairM (gaussian (view t).1) (gaussian (view t).2.1) := by
    rw [joint,Sheet222.parts,Sheet222.parts]
    rfl
  rw [a,v]
  rfl

theorem actualDecode (u z : Room) (h : stable u) (e : Executes step twiceHere u z) :
    let A := joint z.2
    unpack A (twice A) = toJ (pairOf (native u.2) (native z.2)) ∧
    unpack A (twice A) = APFTwoG.TwoWays.pairOf (toN (native u.2)) (toN (native z.2)) := by
  intro A
  obtain ⟨a,b⟩ := shown u z h e
  have bridge (p q : Num4) : toJ (pairOf p q) =
      APFTwoG.TwoWays.pairOf (toN p) (toN q) := rfl
  rw [← bridge,b]
  unfold A
  rw [a]
  exact ⟨(decode _ _).1,(decode _ _).1⟩

end Seeker.Read246

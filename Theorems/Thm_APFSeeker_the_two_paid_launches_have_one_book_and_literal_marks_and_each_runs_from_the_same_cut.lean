/-
APF Foundation Ledger — private research, Seeker 225
name: APFSeeker_the_two_paid_launches_have_one_book_and_literal_marks_and_each_runs_from_the_same_cut
title: Both launches preserve the whole book and literal marks of their common preparation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, First224.
statement: Both launches preserve the whole book and literal marks of their common preparation. The choice of preparation is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_shared_preparation_runs_twice_before_the_home_selector

set_option autoImplicit false

namespace Seeker.Relative225

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst madeFirstF)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (flight)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.First224 (cut early five)
open Seeker.Homes223 (full)

theorem branch (x s : Room) (a : Bool) (h : s.1.2 = common)
    (bit : s.1.1 (addr site a) = true) (e : Executes step prepare x s) :
    let l := put site a s
    let z := move l
    Executes step (get site a) s l ∧ l.1.2 = input a ∧
    Executes step (path a) x z ∧ z.1.2 = arrived a ∧ z.1.1 = s.1.1 ∧ z.2 = s.2 := by
  have r := choose s h a
  have eq := sameEntry s site a bit
  have f : six (put site a s).1.2 = six (input a) := congrArg six r.2
  intro l z
  exact ⟨r.1,r.2,link (link e r.1) (motion (put site a s)),f,eq,rfl⟩

theorem transport (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a : Bool) (m : Memory) :
    let x := FirstPairRecord.start site b m
    Executes step (get site a) (source m) (launch a m) ∧
    (launch a m).1.2 = input a ∧ Executes step (path a) x (stop a m) ∧
    (stop a m).1.2 = arrived a ∧ (stop a m).1.1 = (source m).1.1 ∧
    (stop a m).2 = (source m).2 := by
  intro x
  have r := prepared C hc hr b m
  unfold stop launch
  exact branch x (source m) a r.2 (sourceEntry m a) r.1

end Seeker.Relative225

/-
APF Foundation Ledger — private research, Seeker 201
name: APFSeeker_TheTwoIncomingRowsAndTheCostOfChangingOneOfThem
title: A field from one opposed pair at the diagonal and the two readings on the next y axis
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 138, the original grid, opposed-pair writer and native clock.
statement: A field from one opposed pair at the diagonal and the two readings on the next y axis. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_receiver_reaches_two_served_sources_on_the_next_axis_and_the_complete_paid_finish
import Theorems.Thm_APFSeeker_no_later_grid_row_is_one_raw_sign_room_after_the_exact_original_write
import Theorems.Thm_APFSeeker_the_word_grid_statements_for_held_ring_and_original_service

set_option autoImplicit false

namespace Seeker.Flanks201

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)
open Seeker.Clock200

def tilt (q : Num4) : Num4 := ⟨-q.x,q.r,q.z,-q.y⟩
def back (q : Num4) : Num4 := ⟨q.x,-q.r,-q.z,q.y⟩
def tie (j : Joint2) : Joint2 := (tilt j.1,back j.2)
def linked (F : JField) : Prop := F hub north = tie (F hub site)

def atom (a b c d : ℤ) : Joint2 := (⟨0,0,a,b⟩,⟨c,d,0,0⟩)
def seed (j : Joint2) := onlyAtJ hub hub j
def phase (m : ℕ) : Fin 3 := ⟨m % 3, by omega⟩
def move : ℕ → JField → JField
  | 0,F => F
  | n+1,F => tickSecond (phase n+1) (move n F)

def track (n : ℕ) (k : Fin 3) (F : JField) : Prop :=
  ∃ m : ℕ, m ≤ n ∧ k = phase m ∧
    ∃ a b c d : ℤ, F = move m (seed (atom a b c d))

def noFirstFrag : {g h : Ctx} → Fr g h → Prop
  | _,_,.grid _ (.tick1 _) => False
  | _,_,_ => True

def travel : {g h : Ctx} → Fr g h → ℕ
  | _,_,.grid _ (.tick2 _) => 1
  | _,_,_ => 0

def noFirst : {g h : Ctx} → Word Fr g h → Prop
  | _,_,.nil _ => True
  | _,_,.cons f w => noFirstFrag f ∧ noFirst w

def ticks : {g h : Ctx} → Word Fr g h → ℕ
  | _,_,.nil _ => 0
  | _,_,.cons f w => travel f + ticks w

def partO (q : Num4) : ℤ × ℤ := (q.r-q.z,q.x+q.y)
def partN (q : Num4) : ℤ × ℤ := (q.r+q.z,q.x-q.y)
def fromO (F : JField) := (partO (F hub site).1,partO (F hub site).2)
def fromN (F : JField) := (partN (F hub north).1,partN (F hub north).2)

end Seeker.Flanks201

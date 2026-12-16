/-
APF Foundation Ledger — private research, Seeker 192
name: APFSeeker_relative_inputs_execute_without_inspecting_the_starting_phase
title: A fixed word realizes any relative signal schedule
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The existing move uses the native mark feedback on a level change and the native ring tick on each update. Neither operation needs the source phase as a parameter.
statement: The relative schedule is an actual word. Its drive is relative to the starting input without an initial lookup. Every scheduled endpoint retains the other ring, the complete original task and the spent-prefix guard.
-/
import Definitions.Def_APFSeeker_FixedFeedbackSchedulesRelativeToTheInitialSide
import Theorems.Thm_APFSeeker_a_dark_ring_cannot_be_settled_by_any_sequence_of_drives

set_option autoImplicit false

namespace Seeker.Revive192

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

open Seeker.Withdraw191 (pulse respond oppositeStart joined waitLow)
open APFSib.EightMarks (MeetsAll)


open Seeker.Arity187 (move moved)

theorem issue (s : Room) (d : Bool) (u : List Bool) :
    let z := target s d u
    Executes step (schedule d u) s z ∧ charge (schedule d u) ⊆ keys ∧
    z.1 = s.1 ∧ z.2.1 = s.2.1 ∧ context89 z.2 1 = context89 s.2 1 := by
  induction u generalizing s d with
  | nil => exact ⟨rfl,Finset.empty_subset _,rfl,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨e,q,g,l,o⟩ := Arity187.moves (d == c) s
    obtain ⟨f,r,i,j,k⟩ := ih (moved (d == c) s) c
    refine ⟨(executes_append step (move (d == c)) (schedule c cs) _ _).mpr
      ⟨_,e,f⟩,?_,i.trans g,j.trans l,k.trans o⟩
    rw [schedule,charge_append]
    exact Finset.union_subset q r

theorem method (s : Room) (base d : Bool) (x : Gates) (u : List Bool)
    (h : context89 s.2 0 = (xor base d,x)) : scheduleResult s base d x u := by
  unfold scheduleResult
  induction u generalizing s d x with
  | nil => exact h
  | cons c cs ih =>
    have bits : (xor base d == xor base c) = (d == c) := by
      cases base <;> cases d <;> cases c <;> rfl
    have e := Arity187.update s (xor base d) (xor base c) x h
    rw [bits] at e
    rw [target,side,List.map_cons,consDrive,APFSib.EightMarks.e4Net_step_is_eightStep]
    exact ih _ _ _ e

theorem paid (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (done : Complete C hr b w s)
    (lit : ∀ i, value (s.2.1 i) = true) (d : Bool) (u : List Bool) :
    let z := target s d u
    Complete C hr b (w.append (schedule d u)) z ∧
    (∀ i, value (z.2.1 i) = true) ∧ z.1 = s.1 ∧ z.2.1 = s.2.1 ∧
    context89 z.2 1 = context89 s.2 1 := by
  obtain ⟨go,pay,g,l,o⟩ := issue s d u
  have both : ∀ i, value ((target s d u).2.1 i) = true :=
    fun i => (congrArg value (congrFun l i)).trans (lit i)
  have task := Series150.keepsTask C hr s _ g both done.2.2.1
  exact ⟨addRun C hr b _ _ _ _ done go pay task,both,g,l,o⟩

end Seeker.Revive192

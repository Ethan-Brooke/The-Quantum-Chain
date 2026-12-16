/-
APF Foundation Ledger — private research, Seeker 192
name: APFSeeker_a_further_low_update_excludes_all_signal_only_settling_on_E4
title: One further low tick can destroy the possibility of settling by input alone
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: On both original low phases, after one high and three low updates, the next tick at either level leads into the same three-vector invariant. The intervening sign turn is a different operation.
statement: The two cuts give opposite first signs. Neither cut can reach any fixed state via drive levels. A common sign intervention and drive schedule restores each starting vector.
-/
import Theorems.Thm_APFSeeker_any_future_rest_for_one_interruption_forces_the_whole_ordinary_recovery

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


theorem onEdge (p : Fin 4) (hp : p = 0 ∨ p = 2) :
    (∀ a, APFSib.EightMarks.step e4Net a (risk p) = dark) ∧
    risk p ≠ dark ∧ run (risk p) rescue = eight p := by
  rcases hp with rfl | rfl <;> decide +kernel

theorem lost (p : Fin 4) (hp : p = 0 ∨ p = 2) : ¬ possibleRest e4Net (risk p) := by
  obtain ⟨next,ne,_⟩ := onEdge p hp
  obtain ⟨h,hs,_⟩ := Source190.both.1
  rintro ⟨u,a,eq⟩
  cases u with
  | nil =>
    change APFSib.EightMarks.step e4Net a (risk p) = risk p at eq
    exact ne (eq.symm.trans (next a))
  | cons b u =>
    rw [consDrive,next] at eq
    exact noRest e4Net h hs dark (Or.inl rfl) ⟨u,a,eq⟩

theorem sameNext (a : Bool) (u : List Bool) :
    follow e4Net (risk 0) (a :: u) = follow e4Net (risk 2) (a :: u) := by
  rw [consDrive,consDrive,(onEdge 0 (Or.inl rfl)).1,(onEdge 2 (Or.inr rfl)).1]

theorem noSignal :
    (risk 0 3 = true ∧ risk 2 3 = false) ∧
    (∀ u : List Bool, ∀ a, ¬ held (a,follow e4Net (risk 0) u)) ∧
    (∀ u : List Bool, ∀ a, ¬ held (a,follow e4Net (risk 2) u)) := by
  have aux (p : Fin 4) (hp : p = 0 ∨ p = 2) (u : List Bool) (a : Bool)
      (h : held (a,follow e4Net (risk p) u)) : False := by
    apply lost p hp
    refine ⟨u,a,?_⟩
    rw [APFSib.EightMarks.e4Net_step_is_eightStep]
    exact h
  exact ⟨by decide +kernel,aux 0 (Or.inl rfl),aux 2 (Or.inr rfl)⟩

end Seeker.Revive192

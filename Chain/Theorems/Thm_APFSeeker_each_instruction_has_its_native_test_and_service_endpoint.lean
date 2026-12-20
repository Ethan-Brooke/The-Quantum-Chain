/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_each_instruction_has_its_native_test_and_service_endpoint
title: Each instruction has its native test and service endpoint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: Each instruction has its native test and service endpoint. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_switch_executes_in_the_original_budget_and_its_repeat_restores_every_paid_future

set_option autoImplicit false

namespace Seeker.Switch295

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)
open Seeker.Track294 (view turn checked)
open APFSib.Predictor (run SameFuture)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem early {d : Pair} {ks : List (Option Bool)}
    (h : ready C b (buildWord ks w d)) : ready C b w := by
  induction ks generalizing w d with
  | nil => exact h
  | cons k ks ih =>
    rw [buildWord] at h
    have z := ih h
    cases k with
    | none =>
      unfold offer checked Track294.ask at z
      exact Track294.earlier _ (Track294.earlier _ (Track294.earlier _ z))
    | some k =>
      cases k <;> exact Track294.earlier _ z

theorem movePaid (h : served C hr b w s a) (k : Bool) (d : Pair) :
    served C hr b (offer (some k) w d) (update (some k) s) (command k a) := by
  cases k
  · exact paid h
  · exact firstPaid h

theorem sameBase (s : Room) (k : Option Bool) :
    (update k s).1 = s.1 ∧ context89 (update k s).2 1 = context89 s.2 1 := by
  cases k with
  | none =>
    refine ⟨rfl,Prod.ext rfl ?_⟩
    funext i
    fin_cases i <;> rfl
  | some k =>
    cases k
    · exact ⟨rfl,fixed s⟩
    · exact ⟨rfl,keepOther s 1 0 (by decide)⟩

theorem preserved (ks : List (Option Bool)) (s : Room) :
    (run update ks s).1 = s.1 ∧ context89 (run update ks s).2 1 = context89 s.2 1 := by
  induction ks generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    exact ⟨(ih (update k s)).1.trans (sameBase s k).1,
      (ih (update k s)).2.trans (sameBase s k).2⟩

end Seeker.Switch295

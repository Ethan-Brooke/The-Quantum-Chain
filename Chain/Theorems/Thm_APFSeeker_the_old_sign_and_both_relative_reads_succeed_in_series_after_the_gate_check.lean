/-
APF Foundation Ledger — private research, Seeker 293
name: APFSeeker_the_old_sign_and_both_relative_reads_succeed_in_series_after_the_gate_check
title: The old sign and both relative reads succeed in series after the gate check
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, master e6e14ea4.
statement: The old sign and both relative reads succeed in series after the gate check. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_actual_home_trial_aligns_without_a_supplied_phase_and_can_move_off_again

set_option autoImplicit false

namespace Seeker.Home293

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

/-- The old sign test itself is executed before the two new reads. -/
theorem readAll {i : Fin 4} (h : served C hr b w s (i,3)) (ok : opens (i,3)) :
    served C hr b (offer w) s (i,3) ∧
    (∀ rec k, accepts rec k true (asOne s) ∧
      APFTwoG.MarkWorld.InClass k (rec,asOne s) (secondQ k)) ∧
    served C hr b (runBoth (offer w)) (finish s) (i,3) ∧
    Withdraw191.joined C hr b w (runBoth (offer w)) s (finish s) := by
  have p : served C hr b (offer w) s (i,3) := ⟨(fixedRead h).2.1 ok,h.2⟩
  have e := (aligned _ p).2.1.mpr ok
  have d := ((finalIff p).2 e).1
  exact ⟨p,fun rec k => (oneTrial p rec k).1.mp e,d,coincide h d rfl⟩

theorem sameTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ n : ℕ, (n = 0 ∨ n = 2) ∧ ∀ b : Bool, HeldGrid138.OriginalRun C hr b 0 ∧
    ∀ m : ℕ,
      let q := inspect (again (startLeg 0 0) 3)
      let v := (walk q n).append (laps101 m)
      let y := room101 m (travel (reached home 3) n)
      (∀ rec k, accepts rec k true (asOne y) ∧
        APFTwoG.MarkWorld.InClass k (rec,asOne y) (secondQ k)) ∧
      Complete C hr b (offer v) y ∧
      Withdraw191.joined C hr b v (runBoth (offer v)) y (finish y) := by
  obtain ⟨a,h⟩ := originalPair C hc hr
  have cover : ∀ i : Fin 4, opens (i+0,3) ∨ opens (i+2,3) := by
    unfold opens
    decide +kernel
  have take : ∃ n : ℕ, (n = 0 ∨ n = 2) ∧
      opens (a.1+⟨n % 4,Nat.mod_lt _ (by decide)⟩,3) := by
    rcases cover a.1 with t|t
    · exact ⟨0,Or.inl rfl,t⟩
    · exact ⟨2,Or.inr rfl,t⟩
  obtain ⟨n,valid,ok⟩ := take
  refine ⟨n,valid,fun b => ⟨(h b).1,fun m => ?_⟩⟩
  obtain ⟨u,t,_,j⟩ := readAll (downstream (h b).2 n m).1 ok
  exact ⟨t,u.1,j⟩

end Seeker.Home293

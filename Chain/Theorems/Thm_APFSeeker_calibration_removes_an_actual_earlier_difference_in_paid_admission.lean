/-
APF Foundation Ledger — private research, Seeker 293
name: APFSeeker_calibration_removes_an_actual_earlier_difference_in_paid_admission
title: Calibration removes an actual earlier difference in paid admission
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, master e6e14ea4.
statement: Calibration removes an actual earlier difference in paid admission. Original B06 trial and full union. No autonomous selection is presumed.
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

theorem jointLimit {v : LocalWord} {t : Room} {d : Pair}
    (l : served C hr b w s a) (r : served C hr b v t d)
    (field : s.1 = t.1) (first : a.1 = d.1)
    (lh : fits C b w) (rh : fits C b v) :
    Withdraw191.joined C hr b w v s t := by
  have e : a = d := Prod.ext first (((fitIff l).mp lh).trans ((fitIff r).mp rh).symm)
  subst d
  exact coincide l r field

theorem merge {v : LocalWord} {t : Room} {d : Pair}
    (l : served C hr b w s a) (r : served C hr b v t d)
    (field : s.1 = t.1) (first : a.1 = d.1) :
    Withdraw191.joined C hr b (again w 3) (again v 3) (reached s 3) (reached t 3) := by
  obtain ⟨i,gi,_⟩ := fromAny l 0
  obtain ⟨j,gj,_⟩ := fromAny r 0
  exact jointLimit i j (gi.trans (field.trans gj.symm)) first ((fitIff i).mpr rfl) ((fitIff j).mpr rfl)

end Seeker.Home293

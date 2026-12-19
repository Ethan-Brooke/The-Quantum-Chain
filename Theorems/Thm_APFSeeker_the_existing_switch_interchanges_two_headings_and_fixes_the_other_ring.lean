/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_the_existing_switch_interchanges_two_headings_and_fixes_the_other_ring
title: The existing switch interchanges two headings and fixes the other ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: The existing switch interchanges two headings and fixes the other ring. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_FourChecksOnTheFirstHeldRing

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

theorem effect (s : Room) :
    context89 (changed s).2 0 =
      let z := context89 s.2 0
      let f := flipAt (value (s.2.1 0)) (z.2 3)
      (f z.1, fun i => if i.val < 4 then z.2 i else f (z.2 i)) := by
  dsimp only
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> rfl

theorem table (i : Fin 4) :
    (flipAt true (eight i 3) (Interface149.input i),
      fun k : Fin 8 => if k.val < 4 then eight i k else flipAt true (eight i 3) (eight i k)) =
        (Interface149.input (perm i),eight (perm i)) := by
  apply Prod.ext
  · revert i; decide +kernel
  · funext k
    revert i k; decide +kernel

theorem fixed (s : Room) :
    context89 (changed s).2 1 = context89 s.2 1 := by
  change APFMark.Inside.readsCell (APFMark.Inside.secondOf (Fiber220.change s.2)) = _
  exact congrArg APFMark.Inside.readsCell (Fiber220.secondFixed s.2)

theorem action (h : served C hr b w s a) : paired (changed s) (leftOnly perm a) := by
  have d : context89 s.2 0 = (Interface149.input a.1,eight a.1) := h.2.2.1
  refine ⟨?_,(fixed s).trans h.2.2.2⟩
  unfold Prepare150.atPhase
  rw [effect,h.2.1 0,d]
  exact table a.1

end Seeker.Switch295

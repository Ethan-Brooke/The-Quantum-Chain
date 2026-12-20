/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_one_fixed_contact_between_switches_tests_the_missing_sign_and_restores_every_paid_future
title: One fixed contact between switches tests the missing sign and restores every paid future
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: One fixed contact between switches tests the missing sign and restores every paid future. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_held_drive_signs_recover_the_correctly_timed_answer
import Theorems.Thm_APFSeeker_a_single_wire_on_the_held_marks_computes_both_complementary_ports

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

theorem display (h : served C hr b w s a) :
    Complete C hr b (w.append sense) (shown s) := by
  have ex : Executes step sense s (shown s) := ⟨_,⟨trivial,rfl⟩,rfl⟩
  have lit : ∀ i, value ((shown s).2.1 i) = true := by
    rw [(reset s).1]
    exact h.2.1
  exact addRun C hr b _ _ _ _ h.1 ex cost
    (Series150.keepsTask C hr s _ rfl lit h.1.2.2.1)

theorem posted (h : served C hr b w s a) :
    let y := shown (changed s)
    Complete C hr b ((w.append Fiber220.pulse).append sense) y ∧
    context89 y.2 1 = context89 s.2 1 ∧
    Cells151.bit y (site 0) = indicator a ∧ Cells151.bit y (site 1) = !indicator a :=
  ⟨display (paid h), (reset (changed s)).2.2.trans (fixed s),ports (action h)⟩

theorem acquire (h : served C hr b w s a) (t : Bool) :
    (ready C b (test w t) ↔ t = mixed a) ∧
    (t = mixed a → served C hr b ((test w t).append (Reference292.pulse true)) (finish s) a) := by
  have q := Cells151.completeRead C hr b _ _ (display h) (Track294.port t)
  rw [portIff h.2.2] at q
  refine ⟨q.1,fun e => ?_⟩
  have r := appendPulse (q.2.1 e) (by rw [(reset s).1]; exact h.2.1) true
  rw [(reset s).2.1] at r
  exact ⟨r,(Reference292.total h).2.1.2⟩

theorem physical (h : served C hr b w s a) (t : Bool) :
    (ready C b (direct w t) ↔ t = indicator a) ∧
    (t = indicator a → served C hr b (direct w t) (returnAt s) a ∧
      Withdraw191.joined C hr b w (direct w t) s (returnAt s)) := by
  have q := acquire (paid h) t
  have ok (e : t = indicator a) : served C hr b (direct w t) (returnAt s) a := by
    have z := paid (q.2 e)
    rw [lossless] at z
    exact z
  exact ⟨⟨fun d => q.1.mp (Track294.earlier _ (Track294.earlier _ d)),
    fun e => (ok e).1.2.1⟩,fun e => ⟨ok e,coincide h (ok e) rfl⟩⟩

end Seeker.Switch295

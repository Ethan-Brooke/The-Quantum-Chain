/-
APF Foundation Ledger — private research, Seeker 296
name: APFSeeker_the_raw_rooms_differ_even_when_no_paid_continuation_can_distinguish_them
title: The raw rooms differ even when no paid continuation can distinguish them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295 and master c9a3405e.
statement: The raw rooms differ even when no paid continuation can distinguish them. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_double_knocks_lose_their_opposite_answers_and_keep_the_joint_reading
import Theorems.Thm_APFSeeker_a_single_word_cannot_merge_only_the_opposite_raw_rooms_while_keeping_the_joint_classes
import Theorems.Thm_APFSeeker_one_fixed_wire_on_the_named_service_keeps_exactly_the_eight_joint_classes
import Theorems.Thm_APFSeeker_ordinary_turns_and_the_switch_have_different_descent_laws_after_the_sign_is_lost

set_option autoImplicit false

namespace Seeker.Fold296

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
open Seeker.Contact (Memory)
open APFMark.Inside (drawCell sideAt)
open Seeker.Track294 (afterTwo twiceRoom twiceWord)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair} {v : LocalWord} {t : Room} {d : Pair}

theorem identicalOutput (h : served C hr b w s a) (k : served C hr b v t d)
    (e : result s = result t) : view a = view d := by
  apply (reprIff _ _).mp
  exact Frame194.recover (paid h) (paid k) (congrArg (Cells151.residual C) e)

theorem sendRun (s : Room) : Executes step send s (result s) := ⟨_,⟨trivial,rfl⟩,rfl⟩

theorem rawDiff (h : served C hr b w s a) :
    result (twiceRoom s true) ≠ result (twiceRoom s false) := by
  intro eq
  have f := collapse s send (sendRun _) (sendRun _) (sendRun _) eq
  exact jointDiff a (identicalOutput (Track294.twicePaid h true) h f)

theorem loss (h : served C hr b w s a) :
    (ready C b (Switch295.direct (twiceWord w true) true) ↔
      ¬ ready C b (Switch295.direct (twiceWord w false) true)) ∧
    result (twiceRoom s true) ≠ result (twiceRoom s false) ∧
    Withdraw191.joined C hr b ((twiceWord w true).append send)
      ((twiceWord w false).append send) (result (twiceRoom s true)) (result (twiceRoom s false)) :=
  ⟨oppositePort (Track294.twicePaid h true) (Track294.twicePaid h false) (Track294.gap a).1,
    rawDiff h,(across h).2⟩

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ a : Pair, ∀ b, HeldGrid138.OriginalRun C hr b 0 ∧
      served C hr b (startLeg 0 0) home a ∧
      let w := startLeg 0 0
      let u := twiceWord w true
      let v := twiceWord w false
      let x := result (twiceRoom home true)
      let y := result (twiceRoom home false)
      ¬future C b u v ∧ x ≠ y ∧
      Withdraw191.joined C hr b (u.append send) (v.append send) x y := by
  obtain ⟨a,g⟩ := originalPair C hc hr
  refine ⟨a,fun b => ?_⟩
  have h := (g b).2
  exact ⟨(g b).1,h,(across h).1,(loss h).2⟩

end Seeker.Fold296

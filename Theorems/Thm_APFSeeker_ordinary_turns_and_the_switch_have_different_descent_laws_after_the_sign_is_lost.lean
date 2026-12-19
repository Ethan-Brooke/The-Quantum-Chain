/-
APF Foundation Ledger — private research, Seeker 296
name: APFSeeker_ordinary_turns_and_the_switch_have_different_descent_laws_after_the_sign_is_lost
title: Ordinary turns and the switch have different descent laws after the sign is lost
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295 and master c9a3405e.
statement: Ordinary turns and the switch have different descent laws after the sign is lost. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_after_the_contact_all_paid_tests_agree_exactly_on_the_product_and_matrix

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

theorem ordinary (h : served C hr b w s a) (k : served C hr b v t d)
    (g : s.1 = t.1) :
    future C b (w.append send) (v.append send) ↔
      SameFuture Track294.shift view a d := by
  rw [exactFutures h k g,Track294.ordinary,Track294.viewIff]

theorem switchBefore (h : served C hr b w s a) (k : served C hr b v t d)
    (g : s.1 = t.1) (e : d = half a) :
    ¬ future C b ((w.append Fiber220.pulse).append send)
      ((v.append Fiber220.pulse).append send) := by
  have ne := Switch295.breaks a
  change view (Switch295.leftOnly Switch295.perm a) ≠
    view (Switch295.leftOnly Switch295.perm (half a)) at ne
  rw [← e] at ne
  exact fun ok => ne ((exactFutures (Switch295.paid h) (Switch295.paid k) g).mp ok)

theorem switchAfter (h : served C hr b w s a) (k : served C hr b v t d)
    (g : s.1 = t.1) (e : d = half a) :
    Withdraw191.joined C hr b ((w.append send).append Fiber220.pulse)
      ((v.append send).append Fiber220.pulse)
      (Switch295.changed (result s)) (Switch295.changed (result t)) := by
  apply (joinedIff (Switch295.paid (paid h)) (Switch295.paid (paid k)) g).mpr
  exact congrArg (Switch295.leftOnly Switch295.perm)
    ((reprIff a d).mpr ((Track294.viewIff a d).mpr (.inr e)))

end Seeker.Fold296

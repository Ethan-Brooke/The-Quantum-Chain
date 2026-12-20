/-
APF Foundation Ledger — private research, Seeker 296
name: APFSeeker_the_selective_loss_persists_at_every_aligned_flight_length_on_the_original_trial
title: The selective loss persists at every aligned flight length on the original trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295 and master c9a3405e.
statement: The selective loss persists at every aligned flight length on the original trial. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_raw_rooms_differ_even_when_no_paid_continuation_can_distinguish_them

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem rawFlight (h : served C hr b w s a) (n : ℕ) :
    result (room101 n (twiceRoom s true)) ≠ result (room101 n (twiceRoom s false)) := by
  have cut := along (laps101 n) (start s) (Orbit101.lapRun101 n _)
    (Orbit101.lapRun101 n _) (Orbit101.lapRun101 n _)
  have done := along send cut (sendRun _) (sendRun _) (sendRun _)
  intro eq
  exact jointDiff a (identicalOutput (Way278.flyPaid (Track294.twicePaid h true) n)
    (Way278.flyPaid h n) (inheritEq done eq))

theorem during (h : served C hr b w s a) (n : ℕ) :
    let u := (twiceWord w true).append (laps101 n)
    let v := (twiceWord w false).append (laps101 n)
    let x := room101 n (twiceRoom s true)
    let y := room101 n (twiceRoom s false)
    served C hr b u x (afterTwo a true) ∧ served C hr b v y (afterTwo a false) ∧
    x.1 = y.1 ∧
    (ready C b (Switch295.direct u true) ↔ ¬ready C b (Switch295.direct v true)) ∧
    ¬future C b u v ∧ result x ≠ result y ∧
    Withdraw191.joined C hr b (u.append send) (v.append send) (result x) (result y) := by
  have l := Way278.flyPaid (Track294.twicePaid h true) n
  have r := Way278.flyPaid (Track294.twicePaid h false) n
  have g := Way278.flightEq _ _ (start s).1 n
  have z := merge l r g (Track294.gap a).1
  exact ⟨l,r,g,oppositePort l r (Track294.gap a).1,z.1,rawFlight h n,z.2⟩

theorem noGridRead {k : Ctx} (s : Room) (a : Pair) (n : ℕ) (p : Word Fr gTwo k)
    {x y : St k} (l : Executes step p (room101 n (twiceRoom s true)) x)
    (r : Executes step p (room101 n (twiceRoom s false)) y)
    (read : APFPaper6.TiedGrid.St → Bool) :
    ¬(read x.1 = Switch295.indicator (afterTwo a true) ∧
      read y.1 = Switch295.indicator (afterTwo a false)) := by
  have eq := Way278.common p (Way278.flightEq _ _ (start s).1 n) l r
  rintro ⟨j,k'⟩
  have z := j.symm.trans ((congrArg read eq).trans k')
  rw [(Track294.gap a).1] at z
  exact (Switch295.blind (afterTwo a true)).2.2.2 z

end Seeker.Fold296

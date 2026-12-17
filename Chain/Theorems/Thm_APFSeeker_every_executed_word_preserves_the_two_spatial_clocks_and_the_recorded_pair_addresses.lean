/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_every_executed_word_preserves_the_two_spatial_clocks_and_the_recorded_pair_addresses
title: Every finite executed word in the original grammar preserves both clock conditions and all pair entries
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: Every finite executed word in the original grammar preserves both clock conditions and all pair entries. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_cyclic_ticks_preserve_the_relative_parity_of_both_ways
import Theorems.Thm_APFSeeker_the_way_and_pair_makings_preserve_the_clock_of_every_occupied_place_and_record

set_option autoImplicit false

namespace Seeker.Clock200

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)

variable {o : V3}

theorem grid {c d : GCtx} (f : TiedGrid.Fr c d) {x : TiedGrid.St}
    (good : fits o c x) (go : TiedGrid.runs f x) : fits o d (TiedGrid.act f x) := by
  cases f with
  | rd => exact good
  | rdPair => exact good
  | mk w p u => exact ⟨filterOne good.1 w p u,wayBook good.2 w p u⟩
  | mkPair p u => exact ⟨filterBoth good.1 p u,pairBook good.2 good.1 go⟩
  | tick1 => exact ⟨leftStep good.1,good.2⟩
  | tick2 => exact ⟨rightStep good.1,good.2⟩

theorem fragment {g h : Ctx} (f : Fr g h) {x : St g}
    (good : fits o g.1 x.1) (go : runs f x) : fits o h.1 (act f x).1 := by
  cases f with
  | grid _ a => exact grid a good go
  | marks => exact good
  | knockBoth => exact ⟨phaseStep good.1,good.2⟩

theorem along {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (go : Executes step w x y) (good : fits o g.1 x.1) : fits o h.1 y.1 := by
  induction w with
  | nil => cases go; exact good
  | cons f tail ih =>
    obtain ⟨z,⟨ok,rfl⟩,rest⟩ := go
    exact ih rest (fragment f good ok)

theorem point (o : V3) (j : TwoWays.Joint2) :
    support o (0,0) (onlyAtJ o o j) := by
  intro p q nz
  simp only [onlyAtJ] at nz
  split at nz
  · next both =>
      rw [both.1,both.2]
      exact ⟨center o,center o⟩
  · exact False.elim (nz rfl)

theorem fromSource (o : V3) (b : Bool) (m : Seeker.Contact.Memory)
    {g : Ctx} {w : Word Fr gTwo g} {y : St g}
    (go : Executes step w (FirstPairRecord.start o b m) y) : fits o g.1 y.1 :=
  along w go ⟨point o (FirstPairRecord.rawJoint b),fun _ _ _ e => False.elim (Bool.false_ne_true e)⟩

theorem fromLaunch {b : Bool} {g : Ctx} {w : Word Fr gTwo g} {y : St g}
    (go : Executes step w (launch b) y) : fits site g.1 y.1 :=
  fromSource site b named83 go

end Seeker.Clock200

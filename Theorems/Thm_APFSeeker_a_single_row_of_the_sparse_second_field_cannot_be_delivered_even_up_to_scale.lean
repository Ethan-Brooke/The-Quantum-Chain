/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_a_single_row_of_the_sparse_second_field_cannot_be_delivered_even_up_to_scale
title: Even with arbitrary freedom elsewhere no original aligned word can supply the first traveling row with the sparse knock up to a nonzero gain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: Even with arbitrary freedom elsewhere no original aligned word can supply the first traveling row with the sparse knock up to a nonzero gain. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_sparse_knock_is_excluded_even_for_an_arbitrary_length_native_replacement_word
import Theorems.Thm_APFSeeker_keeping_one_scaled_row_away_from_home_fixes_its_lower_entry_at_home

set_option autoImplicit false

namespace Seeker.Mark216
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

theorem noFirst {F : JField} {L : ℕ} {d : ℂ} (n : d ≠ 0) (h : 3 ≤ L) (s : Seeded 0 F) :
    ¬ ∀ q, (see F site q).1 = d • (see (placedKnock (cube L) (endpoint 2).1.2) site q).1 := by
  intro all
  have r := oneRow n s (fun q ne => by rw [all q,cubeOff h (by decide) q ne])
  rw [all site,hit] at r
  norm_num [n] at r

theorem sparseRow {g : Ctx} {y : St g} (k : g.1.2 = 0)
    (w : Word Fr gTwo g) (e : Executes step w served y)
    {L : ℕ} (h : 3 ≤ L) {d : ℂ} (n : d ≠ 0) :
    ¬ ∀ q, sampleRow y q = d • (see (placedKnock (cube L) (endpoint 2).1.2) site q).1 := by
  have s := anyRun w e base
  rw [k] at s
  exact noFirst n h s

theorem timedRow (a n : ℕ) {g : Ctx} {y : St g} (k : g.1.2 = 0)
    (w : Word Fr gTwo g) (e : Executes step w (room a n) y)
    {L : ℕ} (h : 3 ≤ L) {d : ℂ} (z : d ≠ 0) :
    ¬ ∀ q, sampleRow y q = d • (see (placedKnock (cube L) (endpoint 2).1.2) site q).1 := by
  have s : Seeded 0 (room a n).1.2 := by
    rw [sameGrid]
    exact anyRun _ (Orbit101.lapRun101 n served) base
  have t := anyRun w e s
  rw [k] at t
  exact noFirst z h t

end

end Seeker.Mark216

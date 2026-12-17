/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_one_pair_of_mirror_readings_excludes_every_native_output_at_any_clock
title: The two selected readings have unequal squared magnitudes by 1024 times the square root of three while every native row has equal weights
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: The two selected readings have unequal squared magnitudes by 1024 times the square root of three while every native row has equal weights. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_reached_first_row_has_one_weight_at_all_real_momenta
import Theorems.Thm_APFSeeker_the_first_nonempty_sparse_knock_subtracts_one_home_term_from_every_momentum_report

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

theorem splitWeight {L : ℕ} (h : 3 ≤ L) :
    weight (reading (shifted mode) (sparse L)) - weight (reading mode (sparse L)) =
      1024 * Real.sqrt 3 := by
  rw [(movingPair h).1,(movingPair h).2]
  norm_num [weight,normSq_apply,mul_re,mul_im]
  ring

theorem baseAndShift : realFreq mode ∧ realFreq (shifted mode) := by
  norm_num [realFreq,shifted,mode]

theorem pairOnly {F : Packet} {L : ℕ} (h : 3 ≤ L) {d : ℂ} (n : d ≠ 0)
    (e : weight (reading mode F) = weight (reading (shifted mode) F)) :
    reportAt F id mode ≠ d • reportAt (sparse L) id mode := by
  intro z
  have x : reading mode F = d • reading mode (sparse L) :=
    Prod.ext (congrFun z (Sum.inl 0)) (congrFun z (Sum.inl 1))
  have y : reading (shifted mode) F = d • reading (shifted mode) (sparse L) :=
    Prod.ext (congrFun z (Sum.inr 0)) (congrFun z (Sum.inr 1))
  rw [x,y,scaleWeight,scaleWeight] at e
  have eq := mul_left_cancel₀ (ne_of_gt (normSq_pos.mpr n)) e
  have dif := splitWeight h
  rw [eq,sub_self] at dif
  exact (ne_of_gt (show (0:ℝ) < 1024 * Real.sqrt 3 by positivity)) dif.symm

theorem anyClock {g : Ctx} {y : St g} (w : Word Fr gTwo g) (e : Executes step w served y)
    {L : ℕ} (h : 3 ≤ L) {d : ℂ} (n : d ≠ 0) :
    reportAt (sampleRow y) id mode ≠ d • reportAt (sparse L) id mode :=
  pairOnly h n (flat (anyRun w e base) baseAndShift.1 baseAndShift.2).2

theorem anyClockAfter {g : Ctx} {y : St g} (a j : ℕ)
    (w : Word Fr gTwo g) (e : Executes step w (room a j) y)
    {L : ℕ} (h : 3 ≤ L) {d : ℂ} (n : d ≠ 0) :
    reportAt (sampleRow y) id mode ≠ d • reportAt (sparse L) id mode := by
  have s : Seeded 0 (room a j).1.2 := by
    rw [sameGrid]
    exact anyRun _ (Orbit101.lapRun101 j served) base
  exact pairOnly h n (flat (anyRun w e s) baseAndShift.1 baseAndShift.2).2

end

end Seeker.Mark216

/-
APF Foundation Ledger — private research, Seeker 217
name: APFSeeker_one_sparse_mirror_pair_is_reproduced_exactly_while_the_rest_mode_disagrees
title: Exact complex agreement at the moving pair, opposite sign control, and failure at rest
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 and 216, Sib 523.
statement: Exact complex agreement at the moving pair, opposite sign control, and failure at rest. Link data are supplied at launch. The two interpretations of the word are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_lower_sites_add_to_minus_one_and_the_mirror_reads_the_same_correction
import Theorems.Thm_APFSeeker_the_reached_packet_has_an_exact_formula_at_every_momentum

set_option autoImplicit false

namespace Seeker.Link217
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
open Seeker.Mark216
open APFOne.Quarter (LinksQ StQ actQO runsQO stepQO InClassQO)
open APFOne.TurnWriter (writer writeServe)
open APFPaper6.TwoWaysGrid (onlyAtJ gainPair)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFSib.Links (tickSecondThrough tickThrough trueFrom iPow iTurn)
open Seeker.Coupling (put cutQ twiceQ passage trial motion)
open Seeker.Derivation (flat flatFinish flatWrite sameWord)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
noncomputable section

theorem paired (b : Bool) :
    reading mode (packet b) = reading mode (actual true 2) + kick b ∧
    reading (shifted mode) (packet b) = reading (shifted mode) (actual true 2) + kick b := by
  rw [formula,formula,echoHigh,echoLow,echoLow,highPhase,lowPhase]
  norm_num [kick]

theorem fitsPair {L : ℕ} (h : 3 ≤ L) :
    reportAt (packet true) id mode = reportAt (sparse L) id mode ∧
    weight (reading (shifted mode) (packet true)) - weight (reading mode (packet true)) =
      1024 * Real.sqrt 3 := by
  have e (a : Momentum) (v : reading a (packet true) = reading a (actual true 2) + kick true) :
      reading a (packet true) = reading a (sparse L) := by
    rw [v,correction h]
    simp [kick,polarity]
  have x := e _ (paired true).1
  have y := e _ (paired true).2
  constructor
  · unfold reportAt readAt
    rw [x,y]
  rw [x,y]
  exact splitWeight h

theorem reverse :
    (reading mode (packet false)).1 - (reading mode (packet true)).1 = 32*I ∧
    (reading mode (packet false)).2 = (reading mode (packet true)).2 := by
  rw [(paired true).1,(paired false).1]
  norm_num [kick,polarity]
  ring

theorem missesRest (b : Bool) {L : ℕ} (h : 3 ≤ L) :
    (reading (0,0,0) (packet b)).2 - (reading (0,0,0) (sparse L)).2 = -48 := by
  rw [formula,correction h]
  simp [ph,phaseAt]
  ring

end

end Seeker.Link217

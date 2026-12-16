/-
APF Foundation Ledger — private research, Seeker 217
name: APFSeeker_the_two_lower_sites_add_to_minus_one_and_the_mirror_reads_the_same_correction
title: The lower Fourier characters form a conjugate pair with sum minus one on both modes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 and 216, Sib 523.
statement: The lower Fourier characters form a conjugate pair with sum minus one on both modes. Link data are supplied at launch. The two interpretations of the word are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ThreeSignedEdgesOfTheOriginalQuarterTurnTrial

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

theorem highPhase (b : Bool) : ph mode (highOut b) = 1 := by
  simp [ph,phaseAt,mode,highOut]

theorem lowPhase : ph mode (lowOut true) + ph mode (lowOut false) = -1 := by
  let a : ℂ := 2 * (theta : ℂ)
  have v : cos a = -(1/2) := by
    unfold a
    rw [Complex.cos_two_mul,← Complex.ofReal_cos,Return215.trig.2]
    norm_num
  have e : ph mode (lowOut true) = Complex.exp (-(a * I)) := by
    unfold ph
    congr 1
    simp [phaseAt,mode,lowOut,a]
    ring
  have f : ph mode (lowOut false) = Complex.exp (a * I) := by
    unfold ph
    congr 1
    simp [phaseAt,mode,lowOut,a]
    ring
  rw [e,f]
  unfold Complex.cos at v
  rw [neg_mul] at v
  linear_combination 2 * v

theorem echoHigh (b : Bool) : ph (shifted mode) (highOut b) = 1 := by
  rw [phaseJump,highPhase,one_mul]
  cases b <;> norm_num [Coupling.height,highOut,Complex.I_pow_four]

theorem echoLow (b : Bool) : ph (shifted mode) (lowOut b) = ph mode (lowOut b) := by
  rw [phaseJump]
  cases b <;> norm_num [Coupling.height,lowOut,Complex.I_pow_four]

end

end Seeker.Link217

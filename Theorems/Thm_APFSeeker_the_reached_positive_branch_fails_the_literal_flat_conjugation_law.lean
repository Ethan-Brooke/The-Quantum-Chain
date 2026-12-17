/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_the_reached_positive_branch_fails_the_literal_flat_conjugation_law
title: The true branch violates the flat law and cannot be an endpoint of the old flat service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: The true branch violates the flat law and cannot be an endpoint of the old flat service. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_next_tube_tick_reads_the_relative_quarter_on_the_same_served_trial
import Theorems.Thm_APFSeeker_a_fixed_nonzero_local_reference_limits_every_equal_size_change_to_a_sign

set_option autoImplicit false

namespace Seeker.Tube226

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFOne.TubeForm (tubeFormLinks)
open APFSib.Undoing (nudgedTube)
open Seeker.TrialField140 (liftRoom setFirst)
open Seeker.Trial142 (served reached context flight)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (keys)
open Seeker.Price086 (bill86)
open APFPaper6.TwoWaysGrid (JField zeroJ)
open Seeker.Trial142 (clock tick)
open APFPaper6.TwoWays (Joint2 firstOpen gainFirst)
open Seeker.Native142 (slice)

open Seeker.Return215 (fieldLaw)
open scoped ComplexConjugate

theorem noFlatLaw (k : Fin 2) (c : ℂ) :
    ¬ fieldLaw c (meet k true).1.1.2 := by
  intro h
  have u := h focus site
  rw [(atMeet k true).1] at u
  simp only [slice,if_true,meeting] at u
  let z := c * Return215.tag focus * Return215.tag site
  have p : conj (4 : ℂ) = z * 4 := by
    simpa only [APFOne.WeylStep.toC,Int.cast_ofNat,Int.cast_zero,zero_mul,add_zero] using u.1.1
  have q : conj (4 : ℂ) = -z * 4 := by
    simpa only [APFOne.WeylStep.toC,Int.cast_ofNat,Int.cast_zero,zero_mul,add_zero] using u.2.1
  rw [neg_mul,← p] at q
  have four : conj (4 : ℂ) = 4 := by apply Complex.ext <;> norm_num
  rw [four] at q
  norm_num at q

theorem outside (k : Fin 2) {g : Ctx} (v : Word Fr gTwo g) {y : St g}
    (e : Executes step v Mirror209.served y) :
    y.1.2 ≠ (meet k true).1.1.2 := by
  obtain ⟨_,c,_,h⟩ := Return215.afterService v e
  intro eq
  rw [eq] at h
  exact noFlatLaw k c h

theorem localComparison (k : Fin 2) :
    ¬ ∀ a, ∃ c, fieldLaw c (meet k a).1.1.2 := by
  intro h
  choose c hc using h
  have e := fun i : Fin 2 => Relative225.atHeading focus site (i,0)
  choose t ht using e
  exact (actualQuarter k).2 ⟨c,t,fun a i => ht i (c a) _ (hc a)⟩

end Seeker.Tube226

/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_a_free_round_meets_the_equal_hand_rest_reading_but_no_word_meets_the_three_momentum_Dirac_test
title: At every original cut a real next round meets the stated Dirac rest reading while even one row fails the three-frequency test for every output
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: At every original cut a real next round meets the stated Dirac rest reading while even one row fails the three-frequency test for every output. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_three_momenta_rule_out_the_master_Dirac_reading_on_one_localized_field
import Theorems.Thm_APFSeeker_the_shifted_pair_of_the_uninterrupted_grid_reads_the_Dirac_round_at_rest
import Theorems.Thm_APFSeeker_the_physical_substitute_for_the_site_reading_exists_exactly_below_the_fourth_address

set_option autoImplicit false
namespace Seeker.Scope214
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond onlyAtJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Orbit101 (room101 laps101)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213
open APFSib.MirrorNode
open Complex Matrix
noncomputable section

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (n : ℕ) :
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b (nextFront n) (endpoint n) ∧
    Complete C hr b (nextFront (n+1)) (endpoint (n+1)) ∧
    Executes step Seeker.Lineage091.flightWord91 (endpoint n) (endpoint (n+1)) ∧
    (∀ u, fits (actual u n) (actual u (n+1)) id id (2 * Real.sqrt 2 : ℝ)
        (Real.pi/4) 1 0) ∧
    (∀ (u : Bool) (w : Word Fr gTwo gTwo) (z : Room),
      Executes step ((nextFront n).append w) (launch b) z →
      ∀ (source dest : Hand → Hand), Function.Injective source → Function.Injective dest →
      ∀ (gain : ℂ), gain ≠ 0 → ∀ μ s : ℝ, s ≠ 0 → Real.cos (s*μ) ≠ 0 →
        ¬ ∀ p, fits (actual u n) (rowAt z u) source dest gain μ s p) ∧
    (∀ c d : ℤ, c ≠ 0 → d ≠ 0 →
      ((∃ (v : Word Fr gTwo gTwo) (z : Room),
        Complete C hr b (Coupling.trial.append v) z ∧
        ∀ {t : Ctx} (w : Word Fr gTwo t),
          InClass C gTwo (launch b) ⟨t,(Coupling.trial.append v).append w⟩ ↔
          paid C (signed c d (endpoint (n+1))) ⟨t,w⟩) ↔ cap C gTwo < 4)) := by
  obtain ⟨h,j,l,_,_,_⟩ := intact C hc hr b n
  exact ⟨h,j,l,(intact C hc hr b (n+1)).2.2.1,
    (Seeker.Lineage091.lapRuns91 _ _).1.mpr (forwardStep n),
    fun u => restExample u n,
    fun u _ z _ source dest hi ho gain hg μ s hs hm =>
      noGlobal u n (rowAt z u) source dest hi ho gain hg μ s hs hm,
    thresholdIff C hc hr b n⟩
end

end Seeker.Scope214

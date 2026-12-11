/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_long_waves_under_the_kept_rule
title: With two directions, the long waves of pass 65 relabelled are patterns of the kept rule, multiplied by one number of weight five; they obey the same stripe law, and a ramp of one is carried at exactly half a hop a record
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_LongWavesKept; Def_APFPaper6_TheKeptRule (pass 67); Thm_APFPaper6_the_stripe_law
 (pass 65), whose stripe law is used. The author's "dig in here as proposed" of 2026-11-19 11:41 HST,
 after his ruling of 11:32 HST.
consumes_inputs: none.
statement: (relabelling_keeps_the_pair_number, relabelling_keeps_the_weight_and_the_flow) relabelling a
 pattern heading by heading changes no pair number, weight or flow.
 (the_kept_table_on_a_relabelled_pattern) the kept table on a relabelled pattern is the relabelling of:
 the pattern, and a quarter turn back of what the table of pass 60 adds to it.
 (relabelled_waves_are_patterns_of_the_kept_rule) so the kept table multiplies a relabelled long wave by
 the one number (1, -2). (what_the_filed_table_reversed_is_the_other_set) and a pattern the table of
 pass 60 reversed, relabelled, by (1, 2). (one_number_of_weight_five) either number multiplies the weight
 by five. (the_stripe_law_under_the_kept_rule) the stripe law of pass 65 holds of the relabelled waves:
 twice the pair number squared is the product of the weights and four times the product of the flows.
 (a_ramp_is_carried_under_the_kept_rule) one record of the kept rule on a ramp at every place gives the
 ramp with its level lowered by twice the sum of the two squares, times (1, -2).
 (a_rampK_lowered_is_the_ramp_moved_along_its_direction) a ramp lowered by four times that sum squared is
 the ramp moved one whole direction along. So a ramp moves a length of that sum in twice as many records:
 half a hop a record.
reading: the long-wave results of pass 65 carry over to the rule kept by the ruling of 11:32 HST. Each
 record now turns a long wave's numbers by a fixed part of a turn and keeps their size, where the rule as
 first filed tripled them. By hand, not typed: the relabelled waves do not lie on the lines of pass 64
 at north and south.
not_claimed: a wave of a set length (by machine the half-angle law is short there by a second-order term
 that does not grow); that the two sets are all the patterns the kept table multiplies by one number
 (not typed); what the fixed turn each record means; the stripes if headings did not count.
-/
import Definitions.Def_APFPaper6_LongWavesKept
import Theorems.Thm_APFPaper6_the_stripe_law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule

theorem relabelling_keeps_the_pair_number (x y : Headings) :
    hpair (relabel x) (relabel y) = hpair x y := by
  simp only [hpair, relabel, gmul, gconj]
  apply Prod.ext <;> dsimp only <;> ring

theorem relabelling_keeps_the_weight_and_the_flow (x : Headings) :
    hweight (relabel x) = hweight x ∧ hflow (relabel x) = hflow x := by
  constructor
  · simp only [hweight, relabel, gmul]; ring
  · simp only [hflow, relabel, gmul]
    apply Prod.ext <;> dsimp only <;> ring

theorem the_kept_table_on_a_relabelled_pattern (x : Headings) :
    tableStepK (relabel x) =
      relabel (hadd x (gscaleH (0, -1) (hadd (tableStep (1, 1) x) (hscale (-1) x)))) := by
  ext <;> simp [tableStepK, relabel, tableStep, hadd, hscale, gscaleH, gmul] <;> ring

theorem relabelled_waves_are_patterns_of_the_kept_rule (a b : ℤ) :
    tableStepK (waveK a b) = gscaleH (1, -2) (waveK a b) := by
  ext <;> simp [tableStepK, waveK, relabel, wave, gscaleH, gmul] <;> ring

theorem what_the_filed_table_reversed_is_the_other_set (x : Headings)
    (hx : tableStep (1, 1) x = hscale (-1) x) :
    tableStepK (relabel x) = gscaleH (1, 2) (relabel x) := by
  rw [the_kept_table_on_a_relabelled_pattern, hx]
  ext <;> simp [relabel, hadd, hscale, gscaleH, gmul] <;> ring

theorem one_number_of_weight_five (x : Headings) :
    hweight (gscaleH (1, -2) x) = 5 * hweight x ∧ hweight (gscaleH (1, 2) x) = 5 * hweight x := by
  constructor <;> simp only [hweight, gscaleH, gmul] <;> ring

theorem the_stripe_law_under_the_kept_rule (a b c d : ℤ) :
    2 * (hpair (waveK a b) (waveK c d)).1 ^ 2 =
      hweight (waveK a b) * hweight (waveK c d) +
        4 * ((hflow (waveK a b)).1 * (hflow (waveK c d)).1 +
          (hflow (waveK a b)).2 * (hflow (waveK c d)).2) := by
  simp only [waveK, relabelling_keeps_the_pair_number, (relabelling_keeps_the_weight_and_the_flow _).1,
    (relabelling_keeps_the_weight_and_the_flow _).2]
  exact the_stripe_law a b c d

theorem a_ramp_is_carried_under_the_kept_rule (a b β : ℤ) (x : ℤ × ℤ) :
    fieldStepK (rampK a b β) x = gscaleH (1, -2) (rampK a b (β - 2 * (a ^ 2 + b ^ 2)) x) := by
  ext <;>
    simp [fieldStepK, rampK, tableStepK, relabel, wave, waveDir, hscale, hadd, headingTimes, gscaleH,
      gmul] <;>
    ring

theorem a_rampK_lowered_is_the_ramp_moved_along_its_direction (a b β : ℤ) (x : ℤ × ℤ) :
    rampK a b (β - 4 * (a ^ 2 + b ^ 2) ^ 2) x =
      rampK a b β (x.1 - (waveDir a b).1, x.2 - (waveDir a b).2) := by
  ext <;> simp only [rampK, relabel, wave, waveDir, hscale, hadd, headingTimes, gscaleH, gmul] <;> ring

end APFPaper6.TurnRule

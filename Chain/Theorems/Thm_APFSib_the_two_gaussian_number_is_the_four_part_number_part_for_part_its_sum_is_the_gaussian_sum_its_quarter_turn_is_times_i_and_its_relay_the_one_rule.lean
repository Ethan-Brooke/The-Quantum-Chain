/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_two_gaussian_number_is_the_four_part_number_part_for_part_its_sum_is_the_gaussian_sum_its_quarter_turn_is_times_i_and_its_relay_the_one_rule
title: The two-Gaussian number is the four-part number part for part; its sum is the Gaussian sum, its quarter turn is
 times i on each heading, and its relay is the one rule
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 17:25 Pacific: "proceed", to Sib's question "Shall I restate the K4 and K5 ends
 on two Gaussian numbers per heading now, and answer Auditor 194A?" (the builder's tee-up of 17:17, advice (1)). FROM
 written for the Auditor's check that the restated ends say what the ends said. It imports both numbers; no end
 imports it.
status: PROVED (standard axioms).
statement: 1. gadd, gscale, the relay, a making's part and the quarter turn on NumG are nadd, nscale and the original
 world's relay, partOn and quarter on Num4, with the same four whole numbers. 2. NumG is two whole Gaussian numbers,
 one per heading: every pair is the number of exactly one way's number; sums and whole multiples go heading by
 heading; the quarter turn is times i on each heading; the relay is the one rule.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTwoG_TwoWaysAtAPlaceOnTheTwoGaussianNumber
import Definitions.Def_APFPaper6_TwoWaysAtAPlace
import Definitions.Def_APFOccupant_CrossingsAsMapsOfTheCalculusAHopsMapARunsMapAndNumberAndTheTurnNamed

set_option autoImplicit false

namespace APFSib.TwoGaussianBridge

open APFOccupant.Crossings APFTwoG

/-- 1. Part for part: the restated number and its operations are the four-part number's, with the same four
whole numbers. -/
theorem the_two_gaussian_number_is_the_four_part_number_part_for_part :
    (∀ p q : NumG, (⟨(gadd p q).r, (gadd p q).x, (gadd p q).y, (gadd p q).z⟩ : APFPaper6.TurnRule3.Num4) =
      APFPaper6.TurnRule3.nadd ⟨p.r, p.x, p.y, p.z⟩ ⟨q.r, q.x, q.y, q.z⟩) ∧
    (∀ (c : ℤ) (q : NumG), (⟨(gscale c q).r, (gscale c q).x, (gscale c q).y, (gscale c q).z⟩ :
      APFPaper6.TurnRule3.Num4) = APFPaper6.TurnRule3.nscale c ⟨q.r, q.x, q.y, q.z⟩) ∧
    (∀ q : NumG, (⟨(MarkWorld.relay q).r, (MarkWorld.relay q).x, (MarkWorld.relay q).y, (MarkWorld.relay q).z⟩ :
      APFPaper6.TurnRule3.Num4) = APFPaper6.MarkWorld.relay ⟨q.r, q.x, q.y, q.z⟩) ∧
    (∀ (s : Bool) (q : NumG), (⟨(MarkWorld.partOn s q).r, (MarkWorld.partOn s q).x, (MarkWorld.partOn s q).y,
      (MarkWorld.partOn s q).z⟩ : APFPaper6.TurnRule3.Num4) = APFPaper6.MarkWorld.partOn s ⟨q.r, q.x, q.y, q.z⟩) ∧
    (∀ q : NumG, (⟨(TwoWays.quarter q).r, (TwoWays.quarter q).x, (TwoWays.quarter q).y, (TwoWays.quarter q).z⟩ :
      APFPaper6.TurnRule3.Num4) = APFPaper6.TwoWays.quarter ⟨q.r, q.x, q.y, q.z⟩) := by
  refine ⟨fun p q => rfl, fun c q => rfl, fun q => rfl, fun s q => ?_, fun q => rfl⟩
  cases s <;> rfl

/-- 2. The restated number is two whole Gaussian numbers, one for each heading: every pair is the number of
exactly one way's number, sums and whole multiples go heading by heading, the quarter turn is times i on each
heading, and the relay is the one rule. -/
theorem the_two_gaussian_number_is_two_gaussian_numbers :
    (∀ u v : GaussianInt, ∃! q : NumG, q.first = u ∧ q.second = v) ∧
    (∀ p q : NumG, (gadd p q).first = p.first + q.first ∧ (gadd p q).second = p.second + q.second) ∧
    (∀ (c : ℤ) (q : NumG), (gscale c q).first = (c : GaussianInt) * q.first ∧
      (gscale c q).second = (c : GaussianInt) * q.second) ∧
    (∀ q : NumG, (TwoWays.quarter q).first = iG * q.first ∧ (TwoWays.quarter q).second = iG * q.second) ∧
    (∀ q : NumG, (MarkWorld.relay q).first = q.first + iG * q.second ∧
      (MarkWorld.relay q).second = q.first - iG * q.second) := by
  refine ⟨fun u v => ⟨⟨u.re, u.im, v.re, v.im⟩, ⟨rfl, rfl⟩, fun q ⟨h1, h2⟩ => ?_⟩, fun p q => ⟨?_, ?_⟩,
    fun c q => ⟨?_, ?_⟩, fun q => ⟨?_, ?_⟩, fun q => ⟨?_, ?_⟩⟩
  · subst h1; subst h2; rfl
  all_goals
    ext <;> simp [NumG.first, NumG.second, gadd, gscale, TwoWays.quarter, MarkWorld.relay, iG] <;> ring

end APFSib.TwoGaussianBridge

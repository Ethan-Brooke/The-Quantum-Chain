/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFTwoG_the_one_rule_in_gaussian_numbers_on_the_two_gaussian_number
title: The one rule in Gaussian numbers, on the two-Gaussian number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 17:25 Pacific: "proceed", to Sib's question "Shall I restate the K4 and K5 ends
 on two Gaussian numbers per heading now, and answer Auditor 194A?" (the builder's tee-up of 17:17, advice (1)). FROM
 statement 1 of Sib 541 (row 2251), the_one_rule_in_gaussian_numbers, by the table, in APFTwoG.TheFoldFromTheRule;
 nothing else of that file (its other statements do not touch the number).
status: PROVED (standard axioms).
statement: the relay turns a way's Gaussian numbers u = r + x i, v = y + z i to u + i v and u - i v.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTwoG_MarkAndMakingOnTheTwoGaussianNumber
import Definitions.Def_APFOccupant_CrossingsAsMapsOfTheCalculusAHopsMapARunsMapAndNumberAndTheTurnNamed

set_option autoImplicit false

namespace APFTwoG.TheFoldFromTheRule

open APFOccupant.Crossings

/-- 1. The one rule, in Gaussian numbers. -/
theorem the_one_rule_in_gaussian_numbers (q : NumG) :
    (⟨(MarkWorld.relay q).r, (MarkWorld.relay q).x⟩ : GaussianInt) = ⟨q.r, q.x⟩ + iG * ⟨q.y, q.z⟩ ∧
    (⟨(MarkWorld.relay q).y, (MarkWorld.relay q).z⟩ : GaussianInt) = ⟨q.r, q.x⟩ - iG * ⟨q.y, q.z⟩ := by
  refine ⟨?_, ?_⟩ <;> ext <;> simp [MarkWorld.relay, iG]; ring

end APFTwoG.TheFoldFromTheRule

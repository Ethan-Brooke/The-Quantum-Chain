/-
APF Foundation Ledger — private research, Sib
name: APFSib_MixturesOfOtherSheetPairsAndTheirScoreOnTheFourRealSettings
title: Mixtures of other-sheet pairs, and their score on the four real settings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (11:24, "Check messages, incorporate new finding into your analysis and update all again").
 Auditor 228 (on the receiver's actual heading pairs, exchange up to a quarter turn passes for both stores, so it
 cannot settle P10's sign there). The sums-of-pairs packet (Closet 50240d3) and the held-meeting packet (Closet c62f8ea).
status: definitions only.
statement: Supplied definitions.
 1. mixReadC, mixChshC: a mixture of other-sheet pairs (a member beside the conjugate of the other), its reading of a
    joint effect as the weighted sum of its pairs' readings, and its CHSH score on Z, X, B0, B1.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoMembersOfTwoRingsJoinedByPairsAndSumsOfPairsTheTwoLitJointAndFourSettings

set_option autoImplicit false

namespace APFSib.BothSheets

open Matrix Complex APFSib.SumsOfPairs
open scoped Kronecker

/-- 1. A mixture of other-sheet pairs reads a joint effect as the weighted sum of its pairs' readings. -/
noncomputable def mixReadC {k : ℕ} (w : Fin k → ℝ) (xs ys : Fin k → Fin 2 → ℂ) (M : Matrix J J ℂ) : ℝ :=
  ∑ i, w i * (jread (pairC (xs i) (ys i)) M).re

/-- 1. Its CHSH score on the four real settings. -/
noncomputable def mixChshC {k : ℕ} (w : Fin k → ℝ) (xs ys : Fin k → Fin 2 → ℂ) : ℝ :=
  mixReadC w xs ys (Zm ⊗ₖ B0) + mixReadC w xs ys (Zm ⊗ₖ B1) + mixReadC w xs ys (Xm ⊗ₖ B0)
    - mixReadC w xs ys (Xm ⊗ₖ B1)

end APFSib.BothSheets

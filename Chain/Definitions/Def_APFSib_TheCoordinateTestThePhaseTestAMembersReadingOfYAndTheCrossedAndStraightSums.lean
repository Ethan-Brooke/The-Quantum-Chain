/-
APF Foundation Ledger — private research, Sib
name: APFSib_TheCoordinateTestThePhaseTestAMembersReadingOfYAndTheCrossedAndStraightSums
title: The coordinate test, the phase test, a member's reading of Y, and the crossed and straight sums
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 11:35). Sib 623 section 4 (the four settings executed on each side, owed). Seeker
 312 (integer effects are coordinate selections; the phase test reading |z + iw|^2 / 8 on (z, w) / 2). The
 sums-of-pairs packet (Closet 50240d3), the held-meeting packet (Closet c62f8ea) and this seat's locality packet.
status: definitions only.
statement: Supplied definitions.
 1. Q0: the coordinate test of ring 0, diag(1, 0). Pph: the phase test, one half of [[1, i], [-i, 1]].
 2. yv x: a member's reading of Y in coordinates, 2 (re x0 im x1 - im x0 re x1).
 3. crossed v: the real part of v's reading of Y on the first member with Z on the second, plus Z on the first with
    Y on the second. straight v: the real part of Z with Z less Y with Y.
 4. mixCrossed and mixStraight: the same sums for a mixture of pairs.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_StepsAndTestsOfTheTwoMembersOnPairsTheFirstMembersViewOfAJointTestAndRealMembers
import Definitions.Def_APFSib_TwoFlatMembersTheirHeldMeetingTheSecondMembersTurnAndTheTurnedSettings

set_option autoImplicit false

namespace APFSib.NativeTests

open Matrix Complex APFSib.SumsOfPairs APFSib.Locality
open scoped Kronecker

/-- 1. The coordinate test of ring 0. -/
def Q0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- 1. The phase test. -/
noncomputable def Pph : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, I / 2; -I / 2, 1 / 2]

/-- 2. A member's reading of Y, in coordinates. -/
noncomputable def yv (x : Fin 2 → ℂ) : ℝ := 2 * ((x 0).re * (x 1).im - (x 0).im * (x 1).re)

/-- 3. The crossed sum. -/
noncomputable def crossed (v : J → ℂ) : ℝ := (jread v (Ym ⊗ₖ Zm) + jread v (Zm ⊗ₖ Ym)).re

/-- 3. The straight sum. -/
noncomputable def straight (v : J → ℂ) : ℝ := (jread v (Zm ⊗ₖ Zm) - jread v (Ym ⊗ₖ Ym)).re

/-- 4. The crossed sum of a mixture of pairs. -/
noncomputable def mixCrossed {k : ℕ} (w : Fin k → ℝ) (xs ys : Fin k → Fin 2 → ℂ) : ℝ :=
  mixRead w xs ys (Ym ⊗ₖ Zm) + mixRead w xs ys (Zm ⊗ₖ Ym)

/-- 4. The straight sum of a mixture of pairs. -/
noncomputable def mixStraight {k : ℕ} (w : Fin k → ℝ) (xs ys : Fin k → Fin 2 → ℂ) : ℝ :=
  mixRead w xs ys (Zm ⊗ₖ Zm) - mixRead w xs ys (Ym ⊗ₖ Ym)

end APFSib.NativeTests

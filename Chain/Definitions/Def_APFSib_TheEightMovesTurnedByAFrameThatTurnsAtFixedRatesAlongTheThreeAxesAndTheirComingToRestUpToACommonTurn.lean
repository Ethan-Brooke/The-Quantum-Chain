/-
APF Foundation Ledger — definitions node (Sib, 2026-12-16; research, record 196)
name: APFSib_TheEightMovesTurnedByAFrameThatTurnsAtFixedRatesAlongTheThreeAxesAndTheirComingToRestUpToACommonTurn
title: The eight moves turned by a frame that turns at fixed rates along the three axes, and their coming to rest up
 to a common turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 09:48 Pacific: "Let's derive the last piece". Used: pass 754's moves,
 sides and sums over the two sides, and pass 755's turn by the knock taken n times (turnBy).
status: RESEARCH, record 196. Not of record.
statement: in words. (1) rateTurnedSum a0 a1 a2 q: the eight moves of a round, each turned by the knock taken
 a0 s0 + a1 s1 + a2 s2 times, where s0, s1, s2 are the sides of the move's body diagonal, summed part by part. It is
 what a round does to a still field read in a frame turning by a0, a1, a2 quarter turns per step along the three
 axes. (2) ComesToRestUpToATurn a0 a1 a2: that sum takes the unit on each part to one and the same Gaussian
 multiple of it, so the round of a still field in that frame is that field turned by a common number.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_ARoundAsThreeOneAxisStepsAfterTheEighthTurnTheHalfOfAMapOnASideATurnAtEachPlaceByItsCountAndTheMovesSoTurned

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.MarkGrid APFOne.RoundWalk

namespace APFSib.FrameRates

/-- 1. The eight moves, each turned by the rates times its diagonal's sides, summed part by part. -/
def rateTurnedSum (a0 a1 a2 : ℤ) (q : Num4) : Num4 :=
  ⟨bsum fun sx => bsum fun sy => bsum fun sz =>
      (turnBy (a0 * sgn sx + a1 * sgn sy + a2 * sgn sz) (roundMove sx sy sz q)).r,
    bsum fun sx => bsum fun sy => bsum fun sz =>
      (turnBy (a0 * sgn sx + a1 * sgn sy + a2 * sgn sz) (roundMove sx sy sz q)).x,
    bsum fun sx => bsum fun sy => bsum fun sz =>
      (turnBy (a0 * sgn sx + a1 * sgn sy + a2 * sgn sz) (roundMove sx sy sz q)).y,
    bsum fun sx => bsum fun sy => bsum fun sz =>
      (turnBy (a0 * sgn sx + a1 * sgn sy + a2 * sgn sz) (roundMove sx sy sz q)).z⟩

/-- 2. It comes to rest up to a common turn: the unit on each part goes to one and the same multiple of it. -/
def ComesToRestUpToATurn (a0 a1 a2 : ℤ) : Prop :=
  ∃ u v : ℤ, rateTurnedSum a0 a1 a2 ⟨1, 0, 0, 0⟩ = ⟨u, v, 0, 0⟩ ∧ rateTurnedSum a0 a1 a2 ⟨0, 0, 1, 0⟩ = ⟨0, 0, u, v⟩

end APFSib.FrameRates

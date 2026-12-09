/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_ACountOfQuarterTurnsAddedAlongTheGridFromTheOrigin
title: A count of quarter turns added along the grid from the origin: the links of a line added from nought to a place on it, and for a way's links, those along the first axis to a place's first coordinate, then along the second, then along the third
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 08:58 Pacific: "yes, do both", to the square and the ring in the quarter-turn
 one world (note of pass 239). Def_APFOne_TheLoopCountOfAWaysLinksAroundASquareOfPlaces.
status: SUPPLIED definition. Nothing is derived from the inputs.
statement: in words.
 1. lineSum f n: for n at least nought, f at nought, one, up to n less one, added; for n below nought,
    f at n, n plus one, up to minus one, added, and the sum taken away.
 2. potential L p: the first way's links along the first axis from the origin to p's first coordinate,
    then along the second axis at that first coordinate to p's second, then along the third to p's third,
    each line added by lineSum.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheLoopCountOfAWaysLinksAroundASquareOfPlaces
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.Quarter

/-- 1. The values of `f` on a line added from nought to `n`, taken away when `n` is below nought. -/
def lineSum (f : ℤ → ZMod 4) (n : ℤ) : ZMod 4 :=
  ∑ i ∈ Finset.range n.toNat, f i - ∑ i ∈ Finset.range (-n).toNat, f (-(i : ℤ) - 1)

/-- 2. A way's links added from the origin to `p`: along the first axis, then the second, then the third. -/
def potential (L : LinksQ) (p : V3) : ZMod 4 :=
  lineSum (fun i => L 0 ⟨i, 0, 0⟩) p.x + lineSum (fun j => L 1 ⟨p.x, j, 0⟩) p.y +
    lineSum (fun k => L 2 ⟨p.x, p.y, k⟩) p.z

end APFOne.Quarter

/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_LongWavesKept3
title: Data for long waves under the kept rule with three directions: its table on a pattern, one record of it on a pattern at every place, and a ramp of a long-wave pattern for it
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 11:41 HST (13:41 by his clock): "dig in here as proposed", after his ruling
 of 11:32 HST (RULING_the_signs_of_the_corners_are_set_by_going_back_2026-11-19).
 Def_APFPaper6_TheKeptRule3 (pass 67); Def_APFPaper6_LongWaves3 (pass 65), whose patterns are used.
standing: SUPPLIED. Bare data. It meets no declared form. The definitions of pass 65 are not changed.
statement: tableStep3K is one record of the kept rule on a pattern of six numbers at a place: each heading
 gets its own number, and from each of the four headings a corner away that heading's number times
 minus (one and the corner's axis). fieldStep3K is one record of the kept rule on a pattern at every
 place: the table, then a hop along the new heading. ramp3K a b c d β is the pattern wave3 a b c d with a
 strength that rises along the pattern's direction, six for each unit of the direction, from the level
 β, with a fixed correction of minus three times each heading's number times its hop along the direction.
-/
import Definitions.Def_APFPaper6_TheKeptRule3
import Definitions.Def_APFPaper6_LongWaves3

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- One record of the kept table with three directions of space: every corner reversed. -/
def tableStep3K (x : Headings6) : Headings6 where
  px := plus5 x.px (qmul (⟨-1, 0, 0, 1⟩ : Num4) x.py) (qmul (⟨-1, 0, 0, -1⟩ : Num4) x.my) (qmul (⟨-1, 0, -1, 0⟩ : Num4) x.pz) (qmul (⟨-1, 0, 1, 0⟩ : Num4) x.mz)
  mx := plus5 x.mx (qmul (⟨-1, 0, 0, -1⟩ : Num4) x.py) (qmul (⟨-1, 0, 0, 1⟩ : Num4) x.my) (qmul (⟨-1, 0, 1, 0⟩ : Num4) x.pz) (qmul (⟨-1, 0, -1, 0⟩ : Num4) x.mz)
  py := plus5 x.py (qmul (⟨-1, 0, 0, -1⟩ : Num4) x.px) (qmul (⟨-1, 0, 0, 1⟩ : Num4) x.mx) (qmul (⟨-1, 1, 0, 0⟩ : Num4) x.pz) (qmul (⟨-1, -1, 0, 0⟩ : Num4) x.mz)
  my := plus5 x.my (qmul (⟨-1, 0, 0, 1⟩ : Num4) x.px) (qmul (⟨-1, 0, 0, -1⟩ : Num4) x.mx) (qmul (⟨-1, -1, 0, 0⟩ : Num4) x.pz) (qmul (⟨-1, 1, 0, 0⟩ : Num4) x.mz)
  pz := plus5 x.pz (qmul (⟨-1, 0, 1, 0⟩ : Num4) x.px) (qmul (⟨-1, 0, -1, 0⟩ : Num4) x.mx) (qmul (⟨-1, -1, 0, 0⟩ : Num4) x.py) (qmul (⟨-1, 1, 0, 0⟩ : Num4) x.my)
  mz := plus5 x.mz (qmul (⟨-1, 0, -1, 0⟩ : Num4) x.px) (qmul (⟨-1, 0, 1, 0⟩ : Num4) x.mx) (qmul (⟨-1, 1, 0, 0⟩ : Num4) x.py) (qmul (⟨-1, -1, 0, 0⟩ : Num4) x.my)

/-- One record of the kept rule on a pattern at every place. -/
def fieldStep3K (ψ : V3 → Headings6) (x : V3) : Headings6 :=
  ⟨(tableStep3K (ψ ⟨x.x - 1, x.y, x.z⟩)).px, (tableStep3K (ψ ⟨x.x + 1, x.y, x.z⟩)).mx,
    (tableStep3K (ψ ⟨x.x, x.y - 1, x.z⟩)).py, (tableStep3K (ψ ⟨x.x, x.y + 1, x.z⟩)).my,
    (tableStep3K (ψ ⟨x.x, x.y, x.z - 1⟩)).pz, (tableStep3K (ψ ⟨x.x, x.y, x.z + 1⟩)).mz⟩

/-- A ramp for the kept rule: `wave3 a b c d` with a strength that rises along its direction. -/
def ramp3K (a b c d β : ℤ) (x : V3) : Headings6 :=
  h6add
    (h6scale (β + 6 * dot (waveDir3 a b c d) x) (wave3 a b c d))
    (h6scale (-3) (headingTimes3 (waveDir3 a b c d) (wave3 a b c d)))

end APFPaper6.TurnRule3

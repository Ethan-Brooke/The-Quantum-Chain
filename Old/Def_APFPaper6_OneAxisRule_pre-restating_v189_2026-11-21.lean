/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_OneAxisRule
title: Data for the one-axis rule with three directions on patterns: its table, one record of it on a pattern at every place, a two-part number laid on the two headings of the first axis, and a ramp of one
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's ruling of 2026-11-19 13:31 HST
 (RULING_at_a_place_with_three_directions_a_way_holds_one_two_part_number_and_nothing_more_2026-11-19) and
 his "Proceed" of 13:35 HST. Def_APFPaper6_CornerEveryRecord (pass 69, the corner numbers of this rule);
 Def_APFPaper6_LongWaves3 (pass 65), whose patterns and directions are used.
standing: SUPPLIED. Bare data. It meets no declared form. That this is the rule for one two-part number
 is this seat's step and is not ruled; the order of the axes (x, then y, then z, then x) is put in by
 hand. No definition on file is changed.
statement: tableStep3N is one record of the one-axis rule on a pattern of six numbers at a place: a
 heading along y gets the numbers of the two headings along x, each times its corner number of pass 61;
 a heading along z those along y; a heading along x those along z. fieldStep3N is one record on a pattern
 at every place: the table, then a hop along the new heading. onFirstAxis a b c d is the two-part number
 with parts (a, b) and (c, d) laid on the two headings along x: (a, b, 0, 0) at px and (0, 0, c, -d) at
 mx, each in its plane of pass 65; its total is the number wave3 a b c d totals, over six. rampX a b c d β
 is that pattern with a strength that rises along the direction waveDir3 a b c d, one for each unit of
 it, from the level β. afterOneRecord a b c d β is the pattern one record of the rule makes of that ramp:
 on the two headings along y, the numbers the long wave wave3 a b c d has there, each with the level one
 hop back. afterTwoRecords a b c d β is the pattern a second record makes of it, on the two headings
 along z.
-/
import Definitions.Def_APFPaper6_CornerEveryRecord
import Definitions.Def_APFPaper6_LongWaves3

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- One record of the one-axis table: each heading gets the numbers of the two headings along the axis
before its own, each times its corner number. -/
def tableStep3N (x : Headings6) : Headings6 where
  px := nadd (qmul (⟨1, 0, 1, 0⟩ : Num4) x.pz) (qmul (⟨1, 0, -1, 0⟩ : Num4) x.mz)
  mx := nadd (qmul (⟨1, 0, -1, 0⟩ : Num4) x.pz) (qmul (⟨1, 0, 1, 0⟩ : Num4) x.mz)
  py := nadd (qmul (⟨1, 0, 0, 1⟩ : Num4) x.px) (qmul (⟨1, 0, 0, -1⟩ : Num4) x.mx)
  my := nadd (qmul (⟨1, 0, 0, -1⟩ : Num4) x.px) (qmul (⟨1, 0, 0, 1⟩ : Num4) x.mx)
  pz := nadd (qmul (⟨1, 1, 0, 0⟩ : Num4) x.py) (qmul (⟨1, -1, 0, 0⟩ : Num4) x.my)
  mz := nadd (qmul (⟨1, -1, 0, 0⟩ : Num4) x.py) (qmul (⟨1, 1, 0, 0⟩ : Num4) x.my)

/-- One record of the one-axis rule on a pattern at every place. -/
def fieldStep3N (ψ : V3 → Headings6) (x : V3) : Headings6 :=
  ⟨(tableStep3N (ψ ⟨x.x - 1, x.y, x.z⟩)).px, (tableStep3N (ψ ⟨x.x + 1, x.y, x.z⟩)).mx,
    (tableStep3N (ψ ⟨x.x, x.y - 1, x.z⟩)).py, (tableStep3N (ψ ⟨x.x, x.y + 1, x.z⟩)).my,
    (tableStep3N (ψ ⟨x.x, x.y, x.z - 1⟩)).pz, (tableStep3N (ψ ⟨x.x, x.y, x.z + 1⟩)).mz⟩

/-- A two-part number laid on the two headings along the first axis. -/
def onFirstAxis (a b c d : ℤ) : Headings6 :=
  ⟨⟨a, b, 0, 0⟩, ⟨0, 0, c, -d⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

/-- A ramp of a two-part number on the first axis, rising along its direction. -/
def rampX (a b c d β : ℤ) (x : V3) : Headings6 :=
  h6scale (β + dot (waveDir3 a b c d) x) (onFirstAxis a b c d)

/-- The pattern one record of the one-axis rule makes of `rampX`: on the two headings along the second
axis, the numbers the long wave `wave3 a b c d` has there, each with the level one hop back. -/
def afterOneRecord (a b c d β : ℤ) (x : V3) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩,
    nscale (β + dot (waveDir3 a b c d) x - (waveDir3 a b c d).y) (wave3 a b c d).py,
    nscale (β + dot (waveDir3 a b c d) x + (waveDir3 a b c d).y) (wave3 a b c d).my,
    ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

/-- The pattern a second record makes: on the two headings along the third axis. -/
def afterTwoRecords (a b c d β : ℤ) (x : V3) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩,
    nadd
      (nscale (β + dot (waveDir3 a b c d) x - (waveDir3 a b c d).z - (waveDir3 a b c d).y)
        (qmul (⟨1, 1, 0, 0⟩ : Num4) (wave3 a b c d).py))
      (nscale (β + dot (waveDir3 a b c d) x - (waveDir3 a b c d).z + (waveDir3 a b c d).y)
        (qmul (⟨1, -1, 0, 0⟩ : Num4) (wave3 a b c d).my)),
    nadd
      (nscale (β + dot (waveDir3 a b c d) x + (waveDir3 a b c d).z - (waveDir3 a b c d).y)
        (qmul (⟨1, -1, 0, 0⟩ : Num4) (wave3 a b c d).py))
      (nscale (β + dot (waveDir3 a b c d) x + (waveDir3 a b c d).z + (waveDir3 a b c d).y)
        (qmul (⟨1, 1, 0, 0⟩ : Num4) (wave3 a b c d).my))⟩

end APFPaper6.TurnRule3

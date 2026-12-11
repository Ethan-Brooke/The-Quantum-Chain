/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_ThereAndBack
title: Data for taking the axes there and back with three directions: the table of corners onto the axis before, one record of it and one record of going straight on, on a pattern at every place, and a pattern with a strength that rises along a direction
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's "Proceed" of 2026-11-19 13:51 HST, to this seat's "Next I would type the
 there-and-back order (weight kept, rate, stripe law) and look at what could pick the middle axis".
 Def_APFPaper6_OneAxisRule (pass 74); Def_APFPaper6_LongWaves3 (pass 65).
standing: SUPPLIED, and NOT ADOPTED. Bare data. It meets no declared form. That the axes are taken there
 and back is a lead of pass 74, by machine, and is not ruled. No definition on file is changed.
statement: tableStep3P is one record of the table of corners onto the axis before: a heading along x gets
 the numbers of the two headings along y, each times its corner number of pass 61; a heading along y
 those along z; a heading along z those along x. fieldStep3P is one record of it on a pattern at every
 place: the table, then a hop along the new heading. fieldStep3S is one record of going straight on:
 each heading's number hops along its heading. rising p q n β is the pattern p with a strength that rises
 along n, one for each unit, from the level β, with the fixed pattern q laid on it.
-/
import Definitions.Def_APFPaper6_OneAxisRule

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- One record of the table of corners onto the axis before. -/
def tableStep3P (x : Headings6) : Headings6 where
  px := nadd (qmul (⟨1, 0, 0, -1⟩ : Num4) x.py) (qmul (⟨1, 0, 0, 1⟩ : Num4) x.my)
  mx := nadd (qmul (⟨1, 0, 0, 1⟩ : Num4) x.py) (qmul (⟨1, 0, 0, -1⟩ : Num4) x.my)
  py := nadd (qmul (⟨1, -1, 0, 0⟩ : Num4) x.pz) (qmul (⟨1, 1, 0, 0⟩ : Num4) x.mz)
  my := nadd (qmul (⟨1, 1, 0, 0⟩ : Num4) x.pz) (qmul (⟨1, -1, 0, 0⟩ : Num4) x.mz)
  pz := nadd (qmul (⟨1, 0, -1, 0⟩ : Num4) x.px) (qmul (⟨1, 0, 1, 0⟩ : Num4) x.mx)
  mz := nadd (qmul (⟨1, 0, 1, 0⟩ : Num4) x.px) (qmul (⟨1, 0, -1, 0⟩ : Num4) x.mx)

/-- One record of corners onto the axis before, on a pattern at every place. -/
def fieldStep3P (ψ : V3 → Headings6) (x : V3) : Headings6 :=
  ⟨(tableStep3P (ψ ⟨x.x - 1, x.y, x.z⟩)).px, (tableStep3P (ψ ⟨x.x + 1, x.y, x.z⟩)).mx,
    (tableStep3P (ψ ⟨x.x, x.y - 1, x.z⟩)).py, (tableStep3P (ψ ⟨x.x, x.y + 1, x.z⟩)).my,
    (tableStep3P (ψ ⟨x.x, x.y, x.z - 1⟩)).pz, (tableStep3P (ψ ⟨x.x, x.y, x.z + 1⟩)).mz⟩

/-- One record of going straight on, on a pattern at every place. -/
def fieldStep3S (ψ : V3 → Headings6) (x : V3) : Headings6 :=
  ⟨(ψ ⟨x.x - 1, x.y, x.z⟩).px, (ψ ⟨x.x + 1, x.y, x.z⟩).mx, (ψ ⟨x.x, x.y - 1, x.z⟩).py,
    (ψ ⟨x.x, x.y + 1, x.z⟩).my, (ψ ⟨x.x, x.y, x.z - 1⟩).pz, (ψ ⟨x.x, x.y, x.z + 1⟩).mz⟩

/-- The pattern `p` with a strength that rises along `n` from the level `β`, with `q` laid on it. -/
def rising (p q : Headings6) (n : V3) (β : ℤ) (x : V3) : Headings6 :=
  h6add (h6scale (β + dot n x) p) q

end APFPaper6.TurnRule3

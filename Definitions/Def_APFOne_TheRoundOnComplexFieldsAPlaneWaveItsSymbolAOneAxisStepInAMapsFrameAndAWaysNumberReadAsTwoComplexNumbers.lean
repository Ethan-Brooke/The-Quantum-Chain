/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 757; research, record 196)
name: APFOne_TheRoundOnComplexFieldsAPlaneWaveItsSymbolAOneAxisStepInAMapsFrameAndAWaysNumberReadAsTwoComplexNumbers
title: The round on complex fields: a plane wave, its symbol, a one-axis step in a map's frame, and a way's number read
 as two complex numbers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 15:18 Pacific: "Derive the two final items".
status: DEFINITIONS; research rows under record 196.
statement: (1) C2: a way's two parts as two complex numbers. (2) toC: a way's number so read. (3) cRelay: the relay
 on complex parts. (4) cTick and cRound: the tick and the round on complex fields. (6) kAt and (7) phaseAt: a
 momentum's component on an axis and its phase at a place. (8) planeWave. (9) cdiag: what one tick does to a plane
 wave's parts after the relay. (10) symb: the round's symbol. (11) cGx, cGy, cGz: σz, minus σy, σx. (12) cStep: a
 one-axis step on a plane wave, doubled.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_MarksOnTheGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.MarkGrid Complex

namespace APFOne.WeylStep

/-- 1. A way's two parts as two complex numbers. -/
abbrev C2 := ℂ × ℂ

/-- 2. A way's number read as two complex numbers: a = r + xi, b = y + zi. -/
def toC (q : Num4) : C2 := ((q.r : ℂ) + (q.x : ℂ) * I, (q.y : ℂ) + (q.z : ℂ) * I)

/-- 3. The relay on complex parts: (a, b) to (a + ib, a - ib). -/
def cRelay (w : C2) : C2 := (w.1 + I * w.2, w.1 - I * w.2)

/-- 4. The tick along an axis on complex fields: the relay's first output of the field behind, its second of the
field ahead. -/
def cTick (k : Fin 3) (ψ : V3 → C2) : V3 → C2 := fun p => ((cRelay (ψ (behind k p))).1, (cRelay (ψ (ahead k p))).2)

/-- 5. A round of ticks on complex fields: along the second axis, the third, then the first. -/
def cRound (ψ : V3 → C2) : V3 → C2 := cTick 0 (cTick 2 (cTick 1 ψ))

/-- 6. A momentum's component along an axis. -/
def kAt (κ : ℂ × ℂ × ℂ) : Fin 3 → ℂ
  | 0 => κ.1
  | 1 => κ.2.1
  | 2 => κ.2.2

/-- 7. A momentum's phase at a place. -/
def phaseAt (κ : ℂ × ℂ × ℂ) (p : V3) : ℂ := κ.1 * p.x + κ.2.1 * p.y + κ.2.2 * p.z

/-- 8. A plane wave of momentum κ carrying the two parts v. -/
noncomputable def planeWave (κ : ℂ × ℂ × ℂ) (v : C2) : V3 → C2 := fun p => (exp (I * phaseAt κ p) * v.1, exp (I * phaseAt κ p) * v.2)

/-- 9. What one tick along an axis does to a plane wave's parts: the relay, then the first output turned back by
the momentum along that axis and the second turned on by it. -/
noncomputable def cdiag (t : ℂ) (w : C2) : C2 := (exp (-(I * t)) * w.1, exp (I * t) * w.2)

/-- 10. The round's symbol: what a round does to a plane wave's parts. -/
noncomputable def symb (κ : ℂ × ℂ × ℂ) (v : C2) : C2 := cdiag κ.1 (cRelay (cdiag κ.2.2 (cRelay (cdiag κ.2.1 (cRelay v)))))

/-- 11. The three maps on complex parts: σz, -σy and σx. -/
def cGx (w : C2) : C2 := (w.1, -w.2)
def cGy (w : C2) : C2 := (I * w.2, -(I * w.1))
def cGz (w : C2) : C2 := (w.2, w.1)

/-- 12. A one-axis step in a map's frame, on a plane wave of momentum t along the axis, doubled: the map's plus
half turned back by t and its minus half turned on by t. -/
noncomputable def cStep (t : ℂ) (G : C2 → C2) (w : C2) : C2 :=
  (exp (-(I * t)) * (w.1 + (G w).1) + exp (I * t) * (w.1 - (G w).1),
    exp (-(I * t)) * (w.2 + (G w).2) + exp (I * t) * (w.2 - (G w).2))

end APFOne.WeylStep

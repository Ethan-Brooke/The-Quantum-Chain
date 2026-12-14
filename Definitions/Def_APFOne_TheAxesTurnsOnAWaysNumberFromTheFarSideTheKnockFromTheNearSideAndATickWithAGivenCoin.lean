/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 723; research, record 196)
name: APFOne_TheAxesTurnsOnAWaysNumberFromTheFarSideTheKnockFromTheNearSideAndATickWithAGivenCoin
title: The axes' turns on a way's number from the far side, the knock from the near side, and a tick with a given
 coin
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 10:42 Pacific: "derive the tic rule". The way's number is the grid's
 Num4 with the grid's product qmul (row 425: the product's three units are the axes' quarter turns, record 120).
 The grid's tick is MarkGrid.tickField: the relay at each place, then the part on the heading with the axis taken
 from the place behind and the part against it from the place ahead.
status: SUPPLIED definitions; nothing here is an input or a claim.
statement: in words.
 1. unitI, unitJ, unitK: the product's three units, the quarter turns of the first, second and third axes.
 2. farTurn u q: the turn u done to a way's number from the far side (the number times u).
 3. nearTurn u q: the turn u done from the near side (u times the number).
 4. tickWith T k ψ: a tick along axis k with coin T: at each place, the part on the heading with the axis is T of
    what was behind, and the part against it is T of what was ahead.
note: Research row: not an installed count change (record 196). No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFPaper6_MarksOnTheGrid

set_option autoImplicit false

namespace APFOne.TickRule

open APFPaper6.TurnRule3 APFPaper6.MarkGrid

/-- 1. The quarter turn of the first axis. -/
def unitI : Num4 := ⟨0, 1, 0, 0⟩

/-- 1. The quarter turn of the second axis. -/
def unitJ : Num4 := ⟨0, 0, 1, 0⟩

/-- 1. The quarter turn of the third axis. -/
def unitK : Num4 := ⟨0, 0, 0, 1⟩

/-- 2. A turn done to a way's number from the far side. -/
def farTurn (u q : Num4) : Num4 := qmul q u

/-- 3. A turn done to a way's number from the near side. -/
def nearTurn (u q : Num4) : Num4 := qmul u q

/-- 4. A tick along an axis with a given coin. -/
def tickWith (T : Num4 → Num4) (k : Fin 3) (ψ : V3 → Num4) : V3 → Num4 := fun p =>
  ⟨(T (ψ (behind k p))).r, (T (ψ (behind k p))).x, (T (ψ (ahead k p))).y, (T (ψ (ahead k p))).z⟩

end APFOne.TickRule

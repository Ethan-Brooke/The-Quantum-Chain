/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-08; not gated, not reviewed)
name: APFOne_AWordMadeUnitAtAPlaceTheThreeTablesMultipliedInEveryOrderEachWithItsOrdersSignAndTheQuarterTurnAsATable
title: Three tables multiplied in every order, each product with the sign of its order; the quarter turn i as a table; a table's part off the table one; and a place's word-made unit: the parts off the table one of the side reading, one tick read ahead and four ticks read back against the axis, so multiplied
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 14:15 Pacific: "you are going to need to derive the
 answers you seek"; 15:03: "Proceed". NOTE pass 463, section 2: the word-made unit as an element is to be typed.
 Record 135 (a): each place gets its unit from its own words. Row 497: the tables a place reads and their hand.
status: SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words.
 1. alt3 A B C: the six products of A, B and C in every order, those in the order's own sense added and those
    against it taken away.
 2. iOne: i times the table one; the bridge's reading of the common knock.
 3. tlR A: a table less half the real part of its trace times the table one, its part off the table one.
 4. wordUnit L p: alt3 of the parts off the table one of three tables the place p reads through links L: the side
    reading with the axis at p; one tick along the first axis read one step ahead with the axis; and four ticks,
    along the second, first, second and first axes, read back at p against the axis.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheHandOfThreeTablesAPlaceReadsAPlaceMovedLinksTurnedOverAndReadFromMovedPlacesAFieldsMirrorTheCheckerboardHandsAndTheTubeForm

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying

namespace APFOne.TheHandOfAPlace

/-- 1. Three tables multiplied in every order, each with the sign of its order. -/
def alt3 (A B C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  A * B * C - A * C * B - B * A * C + B * C * A + C * A * B - C * B * A

/-- 2. The quarter turn i, as a table. -/
def iOne : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- 3. A table's part off the table one. -/
noncomputable def tlR (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  A - (((A 0 0 + A 1 1).re / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- 4. A place's word-made unit. -/
noncomputable def wordUnit (L : Fin 3 → V3 → ZMod 4) (p : V3) : Matrix (Fin 2) (Fin 2) ℂ :=
  alt3 (tlR (table L [] p p true)) (tlR (table L [.tick 0] p (ahead 0 p) true))
    (tlR (table L [.tick 1, .tick 0, .tick 1, .tick 0] p p false))

end APFOne.TheHandOfAPlace

/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-08; not gated, not reviewed)
name: APFOne_AQuarterTurnAsAComplexNumberTheLoopCountOfASquareInThePlaneTheTwoLoopWordsAndAPlaceSeeingItsUnitThroughItsFourLoopTables
title: A count of quarter turns as a complex number; the loop count of a square in the plane of the first two axes; the two loop words of four ticks; and a place seeing its unit through its four loop tables
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 16:04 Pacific: "50 - hmmmm, seems like cheating - it
 needs a how, can we focus on that next?". Call 50 of the TEE_UP of 16:01: the odd count. Record 135 (a): each place
 gets the unit from its own shortest words that can see flux; Sib's 246, section 2, by script: those are four-tick
 words, and they see only the four squares the place is a corner of. Row 497: the tables a place reads, their
 hand, and the two tables the same through every links.
status: SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words.
 1. qtC m: i to the power m, for a count m of quarter turns.
 2. loopXY L c: the loop count of links L round the square in the plane of the first two axes whose lower corner
    is c: the link along the first axis at c, plus the link along the second axis one step along the first, less
    the link along the first axis one step along the second, less the link along the second axis at c.
 3. loopA: four ticks, along the second, first, second and first axes. loopB: four ticks, along the first,
    second, first and second axes.
 4. The flux on each side of a place p, through the two loop squares on that side of p of the four squares p is
    a corner of: east, the squares with lower corners p and one step back along the second axis; west, one step
    back along the first axis and one step back along both; south, one step back along the second axis and one
    step back along both; north, p and one step back along the first axis.
 5. seesTheUnit L p: at the place p, one of the four loop tables (loopA or loopB, read back at p on either side)
    has a hand not nought against the side reading and one tick read ahead.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheHandOfThreeTablesAPlaceReadsAPlaceMovedLinksTurnedOverAndReadFromMovedPlacesAFieldsMirrorTheCheckerboardHandsAndTheTubeForm

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying

namespace APFOne.TheHandOfAPlace

/-- 1. A count of quarter turns as a complex number. -/
noncomputable def qtC (m : ZMod 4) : ℂ := Complex.I ^ m.val

/-- 2. The loop count of a square in the plane of the first two axes. -/
def loopXY (L : Fin 3 → V3 → ZMod 4) (c : V3) : ZMod 4 :=
  L 0 c + L 1 (ahead 0 c) - L 0 (ahead 1 c) - L 1 c

/-- 3. Four ticks, along the second, first, second and first axes. -/
def loopA : List WorldStep := [.tick 1, .tick 0, .tick 1, .tick 0]

/-- 3. Four ticks, along the first, second, first and second axes. -/
def loopB : List WorldStep := [.tick 0, .tick 1, .tick 0, .tick 1]

/-- 4. The flux through the two squares east of a place. -/
def eastFlux (L : Fin 3 → V3 → ZMod 4) (p : V3) : ZMod 4 := loopXY L p + loopXY L (behind 1 p)

/-- 4. The flux through the two squares west of a place. -/
def westFlux (L : Fin 3 → V3 → ZMod 4) (p : V3) : ZMod 4 :=
  loopXY L (behind 0 p) + loopXY L (behind 1 (behind 0 p))

/-- 4. The flux through the two squares south of a place. -/
def southFlux (L : Fin 3 → V3 → ZMod 4) (p : V3) : ZMod 4 :=
  loopXY L (behind 1 p) + loopXY L (behind 1 (behind 0 p))

/-- 4. The flux through the two squares north of a place. -/
def northFlux (L : Fin 3 → V3 → ZMod 4) (p : V3) : ZMod 4 := loopXY L p + loopXY L (behind 0 p)

/-- 5. A place sees its unit through its four loop tables. -/
def seesTheUnit (L : Fin 3 → V3 → ZMod 4) (p : V3) : Prop :=
  hand (table L [] p p true) (table L [.tick 0] p (ahead 0 p) true) (table L loopA p p false) ≠ 0 ∨
  hand (table L [] p p true) (table L [.tick 0] p (ahead 0 p) true) (table L loopA p p true) ≠ 0 ∨
  hand (table L [] p p true) (table L [.tick 0] p (ahead 0 p) true) (table L loopB p p true) ≠ 0 ∨
  hand (table L [] p p true) (table L [.tick 0] p (ahead 0 p) true) (table L loopB p p false) ≠ 0

end APFOne.TheHandOfAPlace

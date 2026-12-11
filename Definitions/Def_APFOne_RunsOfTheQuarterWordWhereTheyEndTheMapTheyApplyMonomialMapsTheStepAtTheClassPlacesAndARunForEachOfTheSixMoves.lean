/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 309, 2026-11-30; not gated, not reviewed)
name: APFOne_RunsOfTheQuarterWordWhereTheyEndTheMapTheyApplyMonomialMapsTheStepAtTheClassPlacesAndARunForEachOfTheSixMoves
title: Runs of the quarter word's branches: where they end, the map they apply, monomial maps, the step at the class
 places with the Gaussian table's product, and a run for each context, class place and one of the six moves
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 10:28 Pacific: "Proceed", after this seat's report of 10:28 (the
 reachability lemma next: a fresh helper reaches any place and heading of its class in a usable frame). Sib's MSG_286
 (09:59), on the author's "yes, proceed" of 09:58: a fresh helper reaches any place and heading in its class with chance
 above nought. This seat's MSG_288 (10:28): the lemma, with the frame a monomial map. Pass 297's quarter word (quarterRaw,
 quarterNext, qwBranch, qwGtab). The table macroTab is the output of this seat's search script macro.py, kept as
 evidence with the package; every entry is checked by the theorem file, not trusted.
status: DEFINITIONS.
statement: in words.
 1. (qRun) Where a run of the quarter word's branches ends, from a situation.
 2. (qMap) The map that run applies to the number, the first branch rightmost.
 3. (Monomial, GMono) A two by two matrix, complex or of Gaussian whole numbers, with one nonzero entry in each row
    and each column.
 4. (cNext) One step at the class places: the next context and the place's first two coordinates mod two.
 5. (gProd) The product of the Gaussian table's maps along a run from a class place.
 6. (gDisp) The move of a run from a context: the sum of its successes' moves.
 7. (gen) The six moves: plus or minus one in two coordinates, with one sign.
 8. (macroTab, macroRun) For each context, each class place and each of the six moves, a run of three or six branches.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheQuarterWordsRawInstrumentAtEverySituationItsBranchesTheirMapsTheirNextSituationsAndTheMapsAtTheClassPlaces

set_option autoImplicit false

open APFPaper6.TurnRule3 APFSib.WorldInst APFOne.QuarterRaw

namespace APFOne.Reach

/-- 1. Where a run of the quarter word's branches ends. -/
def qRun : Sit → List (Fin 32) → Sit
  | s, [] => s
  | s, j :: js => qRun (quarterNext s j) js

/-- 2. The map a run of the quarter word's branches applies, the first rightmost. -/
noncomputable def qMap : Sit → List (Fin 32) → Matrix (Fin 2) (Fin 2) ℂ
  | _, [] => 1
  | s, j :: js => qMap (quarterNext s j) js * (quarterRaw s).K j

/-- 3. A two by two matrix with one nonzero entry in each row and each column. -/
def Monomial (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 ≠ 0 ∧ M 1 1 ≠ 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0)

/-- 4. The same, for Gaussian whole entries. -/
def GMono (M : Matrix (Fin 2) (Fin 2) GaussianInt) : Prop :=
  (M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 ≠ 0 ∧ M 1 1 ≠ 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0)

/-- 5. The step at the class places: the next context and the place's first two coordinates mod two. -/
def cNext (c : Fin 3) (x y : ℤ) (j : Fin 32) : Fin 3 × ℤ × ℤ :=
  if (qwBranch c j).1 then (c + 1, (x + (qwBranch c j).2.2.1.x) % 2, (y + (qwBranch c j).2.2.1.y) % 2)
  else (c + 1, x, y)

/-- 6. The product of the Gaussian table's maps along a run from a class place. -/
def gProd : Fin 3 → ℤ → ℤ → List (Fin 32) → Matrix (Fin 2) (Fin 2) GaussianInt
  | _, _, _, [] => 1
  | c, x, y, j :: js => gProd (cNext c x y j).1 (cNext c x y j).2.1 (cNext c x y j).2.2 js * qwGtab c x y j

/-- 7. The move of a run from a context: the sum of its successes' moves. -/
def gDisp : Fin 3 → List (Fin 32) → V3
  | _, [] => ⟨0, 0, 0⟩
  | c, j :: js => APFOne.TubeForm.vadd (if (qwBranch c j).1 then (qwBranch c j).2.2.1 else ⟨0, 0, 0⟩) (gDisp (c + 1) js)

/-- 8. The six moves of a step: plus or minus one in two coordinates, all of one sign. -/
def gen : Fin 6 → V3 := ![⟨1, 1, 0⟩, ⟨1, 0, 1⟩, ⟨0, 1, 1⟩, ⟨-1, -1, 0⟩, ⟨-1, 0, -1⟩, ⟨0, -1, -1⟩]

/-- 9. For each context, each class place and each of the six moves, a run of the quarter word's branches. -/
def macroTab : Fin 3 → Fin 2 → Fin 2 → Fin 6 → List (Fin 32) :=
  ![![![![[0, 4, 6, 16, 6, 16], [0, 4, 2, 16, 6, 6], [2, 6, 16], [0, 16, 2], [0, 0, 0, 16, 6, 6], [0, 4, 16]],
      ![[4, 16, 6], [16, 4, 6], [2, 6, 16], [0, 0, 2, 16, 6, 16], [16, 0, 4], [0, 4, 16]]],
    ![![[4, 16, 6], [0, 4, 16, 6, 16, 6], [6, 2, 16], [0, 0, 0, 6, 16, 6], [0, 0, 16, 4, 16, 6], [4, 0, 16]],
      ![[0, 4, 4, 6, 16, 6], [16, 4, 6], [6, 2, 16], [0, 16, 2], [16, 0, 4], [4, 0, 16]]]],
  ![![![[0, 16, 4, 6, 6, 16], [0, 0, 6, 6, 6, 16], [2, 16, 6], [16, 0, 2], [0, 0, 4, 2, 6, 16], [0, 16, 4]],
      ![[16, 4, 6], [4, 6, 16], [0, 4, 2, 6, 16, 6], [0, 0, 6, 2, 16, 16], [0, 4, 16], [0, 0, 0, 6, 16, 6]]],
    ![![[16, 4, 6], [0, 16, 4, 16, 6, 6], [0, 4, 2, 6, 16, 6], [0, 0, 0, 16, 6, 6], [0, 4, 0, 4, 6, 16], [0, 0, 16, 6, 16, 16]],
      ![[2, 16, 16, 6, 0, 6], [4, 6, 16], [2, 16, 6], [16, 0, 2], [0, 4, 16], [0, 16, 4]]]],
  ![![![[0, 2, 6, 16, 16, 6], [2, 16, 6], [16, 2, 6], [0, 2, 16], [0, 16, 2], [16, 0, 4]],
      ![[4, 6, 16], [6, 16, 4], [16, 2, 6], [0, 0, 16, 6, 2, 4], [4, 16, 0], [16, 0, 4]]],
    ![![[4, 6, 16], [6, 16, 4], [16, 6, 2], [0, 0, 0, 6, 6, 16], [4, 16, 0], [16, 4, 0]],
      ![[0, 0, 6, 6, 6, 16], [2, 16, 6], [16, 6, 2], [0, 2, 16], [0, 16, 2], [16, 4, 0]]]]]

/-- 9. The run for a context, a place's first two coordinates mod two, and a move. -/
def macroRun (c : Fin 3) (x y : ℤ) (k : Fin 6) : List (Fin 32) :=
  macroTab c (if x = 1 then 1 else 0) (if y = 1 then 1 else 0) k

end APFOne.Reach

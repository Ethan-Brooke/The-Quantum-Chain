/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-08; not gated, not reviewed)
name: APFOne_TheHandOfThreeTablesAPlaceReadsAPlaceMovedLinksTurnedOverAndReadFromMovedPlacesAFieldsMirrorTheCheckerboardHandsAndTheTubeForm
title: The table a word of ticks and knocks reads at one place from another on one side, and the hand of three tables; a place moved, links turned over and links read from moved places; a field's mirror, retyped from pass 245 for the world's own run; the checkerboard hands and the tube form, and one cell along the second axis
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 14:15 Pacific: "you are going to need to derive the
 answers you seek". NOTE pass 462, section 4: type the orientation of a place's unit, for any links, and its
 reversal under the links turned over, then the checkerboard against the tube form. Row 492 (Sib's hand): the
 world's own steps and their run, and her reading of a number as two complex numbers. Pass 245: the mirror of a
 way's field. Pass 248: the tube form's links, word for word. Sib's 2026-12-03 file and her 253: the side reading
 and one tick then read are the two sharp axes at a place.
status: SUPPLIED definitions. Nothing is derived from the inputs. The table is the bridge's rank-one matrix for one
 outcome without its scale of one half for each tick; the hand only scales by a positive number under that scale.
statement: in words.
 1. shiftV q a: the place q moved by a.
 2. negL L: the links L turned over, each count taken to its negative.
 3. pullL a L: the links read from places moved by a.
 4. Moveless l: a list of the world's own steps in which every step is a tick or the common knock.
 5. par p: the sum of a place's coordinates, modulo four.
 6. mirN q: a number's mirror, the part with the axis conjugated and the part against it conjugated and reversed.
    conjN q: both parts conjugated.
 7. mirF n psi: the field's mirror, each place's number mirrored and turned by n and the place's sum.
 8. shiftOf l: the turn a list's mirror carries: one back for each tick, a half turn for each knock.
 9. partC s q: the part of a number on side s, as one complex number.
 10. readRow L l p q s: what a list reads at q on side s, from the part with the axis one held at p alone and from
     the part against it one held at p alone.
 11. table L l p q s: that row's adjoint times the row, a two by two complex table.
 12. hand A B C: the imaginary part of the trace of the product of three tables.
 13. sg: one, then minus one.
 14. hcb x: one where x is one or two modulo four, else nought.
     cbLinks: the checkerboard hands. Links only along the second axis, on rows whose second coordinate is even:
     hcb of the first coordinate, taken with its sign on rows nought modulo four and reversed on rows two modulo
     four. Its loop counts are one and minus one on the squares whose lower corner has both coordinates even, in
     a checkerboard of two by two cells, and nought elsewhere.
     tubeLinks: the tube form, as pass 248 typed it.
 15. cellY: one cell along the second axis, two steps.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here says a weight is a
 probability.
-/
import Definitions.Def_APFOne_AWaysCarryingThroughAnyLinksTheWorldsOwnStepsTickMakingCommonKnockAndTheOccupantsKnockTheirRunAndTheNumberHeldAloneRunAndReadThere
import Definitions.Def_APFOne_SibsCarryingReadAsTwoComplexNumbersAddingAndReversingANumberTheComplexDeterminantOfTwoPairsAndAPairTimesAComplexNumber
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying APFOne.SibsCarryingByComplexMultiples

namespace APFOne.TheHandOfAPlace

/-- 1. A place moved by `a`. -/
def shiftV (q a : V3) : V3 := ⟨q.x + a.x, q.y + a.y, q.z + a.z⟩

/-- 2. The links turned over. -/
def negL (L : Fin 3 → V3 → ZMod 4) : Fin 3 → V3 → ZMod 4 := fun k q => -L k q

/-- 3. The links read from places moved by `a`. -/
def pullL (a : V3) (L : Fin 3 → V3 → ZMod 4) : Fin 3 → V3 → ZMod 4 := fun k q => L k (shiftV q a)

/-- 4. A list in which every step is a tick or the common knock. -/
def Moveless (l : List WorldStep) : Prop := ∀ st ∈ l, st = WorldStep.knock ∨ ∃ k, st = WorldStep.tick k

/-- 5. The sum of a place's coordinates, modulo four. -/
def par (p : V3) : ZMod 4 := ((p.x + p.y + p.z : ℤ) : ZMod 4)

/-- 6. A number's mirror. -/
def mirN (q : Num4) : Num4 := ⟨q.r, -q.x, -q.y, q.z⟩

/-- 6. A number with both parts conjugated. -/
def conjN (q : Num4) : Num4 := ⟨q.r, -q.x, q.y, -q.z⟩

/-- 7. A field's mirror. -/
def mirF (n : ZMod 4) (ψ : V3 → Num4) : V3 → Num4 := fun p => iPow (n + par p) (mirN (ψ p))

/-- 8. The turn a list's mirror carries. -/
def shiftOf : List WorldStep → ZMod 4
  | [] => 0
  | .tick _ :: l => shiftOf l - 1
  | .make _ _ :: l => shiftOf l
  | .knock :: l => shiftOf l + 2
  | .knockAt _ :: l => shiftOf l

/-- 9. The part of a number on side `s`, as one complex number. -/
noncomputable def partC (s : Bool) (q : Num4) : ℂ := if s then (toC q).1 else (toC q).2

/-- 10. What a list reads at `q` on side `s`, from each part one held at `p` alone. -/
noncomputable def readRow (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (p q : V3) (s : Bool) : Fin 2 → ℂ :=
  ![partC s (runW L l (onlyAt p ⟨1, 0, 0, 0⟩) q), partC s (runW L l (onlyAt p ⟨0, 0, 1, 0⟩) q)]

/-- 11. The table a list reads at `q` on side `s` from `p`. -/
noncomputable def table (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (p q : V3) (s : Bool) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i j => star (readRow L l p q s i) * readRow L l p q s j

/-- 12. The hand of three tables. -/
noncomputable def hand (A B C : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (Matrix.trace (A * B * C)).im

/-- 13. One, then minus one. -/
def sg : Fin 2 → ℂ := ![1, -1]

/-- 14. One where `x` is one or two modulo four. -/
def hcb (x : ℤ) : ZMod 4 := if x % 4 = 1 ∨ x % 4 = 2 then 1 else 0

/-- 14. The checkerboard hands. -/
def cbLinks : Fin 3 → V3 → ZMod 4 := fun k p =>
  if k = 1 then (if p.y % 4 = 0 then hcb p.x else if p.y % 4 = 2 then -hcb p.x else 0) else 0

/-- 14. The tube form, as pass 248 typed it. -/
def tubeLinks : Fin 3 → V3 → ZMod 4 := fun k p =>
  if k = 1 ∧ p.y % 2 = 0 then (((p.x + 1) / 2 : ℤ) : ZMod 4) else 0

/-- 15. One cell along the second axis. -/
def cellY : V3 := ⟨0, 2, 0⟩

end APFOne.TheHandOfAPlace

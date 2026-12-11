/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-08; not gated, not reviewed)
name: APFOne_TheTwentyFourProperTurnsOfTheGridOnPlacesAndOnSquaresAFluxKeptByATurnAndMoveAndEveryPlaceAlikeInSpace
title: The twenty-four proper turns of the grid, each a signed exchange of the axes with no mirror; a turn and move on places and on squares, with the square's turned normal, its new lower corner and the sign its count takes; a flux kept by a turn and move; every place alike in space; and the tube form as a flux
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 15:17 Pacific: "Proceed as asvised". NOTE pass 461,
 section 1, and NOTE pass 464, section 7: NOTE 461's two symmetry steps, with the twenty-four proper turns of the
 grid acting on squares. Record 135 (b): every place alike under the grid's symmetries without mirror. Row 496:
 flux on the squares of the grid, a corner, K in space, closure, the quarter turn about a line along the third axis.
status: SUPPLIED definitions. Nothing is derived from the inputs. The four tables were written by this seat's
 script gen.py (package 475), which also checks, for every turn, that the four corners of a square go to the four
 corners of the square the tables name, and that the loop count of turned links on that square is the sign times
 the loop count before; theorem 1 of this row's theorem file proves the first in Lean.
statement: in words.
 1. vadd3 v w: two triples added.
 2. rot r v: the r-th proper turn of the grid on a place. Turn 0 is no turn. Each turn sends each axis to an axis,
    with or against it, and the three signs and the exchange together keep the hand: no turn is a mirror.
 3. axisImg r n: the axis the r-th turn sends axis n to. sgnImg r n: one if it goes with that axis, minus one if
    against. shiftImg r n: what must be added to the turned lower corner of a square with normal n to give the
    lower corner of the turned square.
 4. act r t v: the r-th turn of v, then the move t.
 5. imgLower r t n c: the lower corner of the square with normal n and lower corner c, turned by r and moved by t.
 6. keeps3 f r t: the turn and move keeps the flux f: the count on each turned square is the count before times
    the sign its normal takes.
 7. H3 f: every place alike in space: for any two places, some turn and move keeps the flux and takes the one to
    the other.
 8. tubeFlux: the tube form as a flux: count one on every square across the third axis whose lower corner has its
    first two coordinates even, nought on every other square.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TubesInSpaceFluxThroughTheSquaresOfTheGridACornerKInSpaceClosureTheQuarterTurnAboutALineAlongTheThirdAxisAndThePlaneSection
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace APFOne.TubesInSpace

/-- 1. Two triples added. -/
def vadd3 (v w : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2)

/-- 2. The r-th proper turn of a place. -/
def rot (r : Fin 24) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  match r.val with
  | 0 => (v.1, v.2.1, v.2.2)
  | 1 => (-v.1, -v.2.1, v.2.2)
  | 2 => (-v.1, v.2.1, -v.2.2)
  | 3 => (v.1, -v.2.1, -v.2.2)
  | 4 => (-v.1, -v.2.2, -v.2.1)
  | 5 => (-v.1, v.2.2, v.2.1)
  | 6 => (v.1, v.2.2, -v.2.1)
  | 7 => (v.1, -v.2.2, v.2.1)
  | 8 => (-v.2.1, -v.1, -v.2.2)
  | 9 => (v.2.1, -v.1, v.2.2)
  | 10 => (-v.2.1, v.1, v.2.2)
  | 11 => (v.2.1, v.1, -v.2.2)
  | 12 => (v.2.2, -v.1, -v.2.1)
  | 13 => (-v.2.2, -v.1, v.2.1)
  | 14 => (-v.2.2, v.1, -v.2.1)
  | 15 => (v.2.2, v.1, v.2.1)
  | 16 => (-v.2.1, v.2.2, -v.1)
  | 17 => (v.2.1, -v.2.2, -v.1)
  | 18 => (-v.2.1, -v.2.2, v.1)
  | 19 => (v.2.1, v.2.2, v.1)
  | 20 => (-v.2.2, -v.2.1, -v.1)
  | 21 => (v.2.2, v.2.1, -v.1)
  | 22 => (v.2.2, -v.2.1, v.1)
  | _ => (-v.2.2, v.2.1, v.1)

/-- 3. The axis the r-th turn sends an axis to. -/
def axisImg (r : Fin 24) (n : Fin 3) : Fin 3 :=
  match r.val with
  | 0 => ![0, 1, 2] n
  | 1 => ![0, 1, 2] n
  | 2 => ![0, 1, 2] n
  | 3 => ![0, 1, 2] n
  | 4 => ![0, 2, 1] n
  | 5 => ![0, 2, 1] n
  | 6 => ![0, 2, 1] n
  | 7 => ![0, 2, 1] n
  | 8 => ![1, 0, 2] n
  | 9 => ![1, 0, 2] n
  | 10 => ![1, 0, 2] n
  | 11 => ![1, 0, 2] n
  | 12 => ![1, 2, 0] n
  | 13 => ![1, 2, 0] n
  | 14 => ![1, 2, 0] n
  | 15 => ![1, 2, 0] n
  | 16 => ![2, 0, 1] n
  | 17 => ![2, 0, 1] n
  | 18 => ![2, 0, 1] n
  | 19 => ![2, 0, 1] n
  | 20 => ![2, 1, 0] n
  | 21 => ![2, 1, 0] n
  | 22 => ![2, 1, 0] n
  | _ => ![2, 1, 0] n

/-- 3. One if the r-th turn sends an axis with the axis it goes to, minus one if against. -/
def sgnImg (r : Fin 24) (n : Fin 3) : ℤ :=
  match r.val with
  | 0 => ![1, 1, 1] n
  | 1 => ![-1, -1, 1] n
  | 2 => ![-1, 1, -1] n
  | 3 => ![1, -1, -1] n
  | 4 => ![-1, -1, -1] n
  | 5 => ![-1, 1, 1] n
  | 6 => ![1, -1, 1] n
  | 7 => ![1, 1, -1] n
  | 8 => ![-1, -1, -1] n
  | 9 => ![-1, 1, 1] n
  | 10 => ![1, -1, 1] n
  | 11 => ![1, 1, -1] n
  | 12 => ![-1, -1, 1] n
  | 13 => ![-1, 1, -1] n
  | 14 => ![1, -1, -1] n
  | 15 => ![1, 1, 1] n
  | 16 => ![-1, -1, 1] n
  | 17 => ![-1, 1, -1] n
  | 18 => ![1, -1, -1] n
  | 19 => ![1, 1, 1] n
  | 20 => ![-1, -1, -1] n
  | 21 => ![-1, 1, 1] n
  | 22 => ![1, -1, 1] n
  | _ => ![1, 1, -1] n

/-- 3. What to add to a square's turned lower corner to give the turned square's lower corner. -/
def shiftImg (r : Fin 24) (n : Fin 3) : ℤ × ℤ × ℤ :=
  match r.val with
  | 0 => ![(0, 0, 0), (0, 0, 0), (0, 0, 0)] n
  | 1 => ![(0, -1, 0), (-1, 0, 0), (-1, -1, 0)] n
  | 2 => ![(0, 0, -1), (-1, 0, -1), (-1, 0, 0)] n
  | 3 => ![(0, -1, -1), (0, 0, -1), (0, -1, 0)] n
  | 4 => ![(0, -1, -1), (-1, -1, 0), (-1, 0, -1)] n
  | 5 => ![(0, 0, 0), (-1, 0, 0), (-1, 0, 0)] n
  | 6 => ![(0, 0, -1), (0, 0, 0), (0, 0, -1)] n
  | 7 => ![(0, -1, 0), (0, -1, 0), (0, 0, 0)] n
  | 8 => ![(-1, 0, -1), (0, -1, -1), (-1, -1, 0)] n
  | 9 => ![(0, 0, 0), (0, -1, 0), (0, -1, 0)] n
  | 10 => ![(-1, 0, 0), (0, 0, 0), (-1, 0, 0)] n
  | 11 => ![(0, 0, -1), (0, 0, -1), (0, 0, 0)] n
  | 12 => ![(0, 0, -1), (0, -1, 0), (0, -1, -1)] n
  | 13 => ![(-1, 0, 0), (-1, -1, 0), (0, -1, 0)] n
  | 14 => ![(-1, 0, -1), (-1, 0, 0), (0, 0, -1)] n
  | 15 => ![(0, 0, 0), (0, 0, 0), (0, 0, 0)] n
  | 16 => ![(-1, 0, 0), (0, 0, -1), (-1, 0, -1)] n
  | 17 => ![(0, -1, 0), (0, -1, -1), (0, 0, -1)] n
  | 18 => ![(-1, -1, 0), (0, -1, 0), (-1, 0, 0)] n
  | 19 => ![(0, 0, 0), (0, 0, 0), (0, 0, 0)] n
  | 20 => ![(-1, -1, 0), (-1, 0, -1), (0, -1, -1)] n
  | 21 => ![(0, 0, 0), (0, 0, -1), (0, 0, -1)] n
  | 22 => ![(0, -1, 0), (0, 0, 0), (0, -1, 0)] n
  | _ => ![(-1, 0, 0), (-1, 0, 0), (0, 0, 0)] n

/-- 4. A turn, then a move. -/
def act (r : Fin 24) (t v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := vadd3 (rot r v) t

/-- 5. The lower corner of a square turned and moved. -/
def imgLower (r : Fin 24) (t : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  vadd3 (vadd3 (rot r c) t) (shiftImg r n)

/-- 6. A turn and move keeps the flux. -/
def keeps3 (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) (r : Fin 24) (t : ℤ × ℤ × ℤ) : Prop :=
  ∀ n c, f (axisImg r n) (imgLower r t n c) = (sgnImg r n : ZMod 4) * f n c

/-- 7. Every place alike in space. -/
def H3 (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) : Prop :=
  ∀ p q : ℤ × ℤ × ℤ, ∃ r t, keeps3 f r t ∧ act r t p = q

/-- 8. The tube form as a flux. -/
def tubeFlux : Fin 3 → ℤ × ℤ × ℤ → ZMod 4 := fun n c =>
  if n = 2 ∧ c.1 % 2 = 0 ∧ c.2.1 % 2 = 0 then 1 else 0

end APFOne.TubesInSpace

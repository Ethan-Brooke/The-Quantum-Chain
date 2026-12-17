/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 720; research, record 196)
name: APFOne_PlacesReadAsTheOrientedCountOfKeptMarksAHopDrawingAnAxisMarkAndTheOccupantsQuarterTurnsAsAxisMarksWithTheirReversesAsTwins
title: Places read as the oriented count of kept marks, a hop drawing an axis mark, and the occupant's quarter turns
 as the axis marks with their reverses as twins
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 10:12 Pacific: "yes", to steps 1 and 2 of this seat's plan of 10:11
 for deriving the grid: (1) a place as the oriented count of the marks that stay drawn, from B01, the kept-record
 sentence (record 124) and oriented multiplicity said of records; (2) the axes as the occupant's six quarter turns
 (row 425, record 120). Built on Sib's row 1039 (the raw form's arithmetic is a grid).
status: SUPPLIED definitions; nothing here is an input or a claim.
statement: in words.
 1. Turn: the grid's product of row 425, whole-number quaternions.
 2. axisMark: the three units, one for each axis.
 3. twin: a mark's reverse.
 4. markHop: a hop on what a place keeps, read by oriented multiplicity: forward adds one axis mark's oriented
    multiplicity, back takes it away (row 1039's hop).
 5. markRecord: a record of a place, whether a mark's oriented multiplicity there is a given whole number.
note: Research row: not an installed count change (record 196). No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace APFOne.PlacesFromMarks

open APFOriented

/-- 1. The grid's product of row 425. -/
abbrev Turn : Type := QuaternionAlgebra ℤ (-1) 0 (-1)

/-- 2. The three axis marks: the three units. -/
def axisMark : Fin 3 → Turn := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- 3. A mark's twin: its reverse. -/
def twin (u : Turn) : Turn := -u

/-- 4. A hop on what a place keeps, read by oriented multiplicity. -/
def markHop {X : Type*} [DecidableEq X] {d : ℕ} (tw : X → X) (ax : Fin d → X) (g : Fin d × Bool)
    (m : Drawing X) : Drawing X :=
  if g.2 then m + omult tw (once (ax g.1)) else m - omult tw (once (ax g.1))

/-- 5. A record of a place: whether a mark's oriented multiplicity there is a given whole number. -/
def markRecord {X : Type*} (k : X × ℤ) (m : Drawing X) : Bool := decide (m k.1 = k.2)

end APFOne.PlacesFromMarks

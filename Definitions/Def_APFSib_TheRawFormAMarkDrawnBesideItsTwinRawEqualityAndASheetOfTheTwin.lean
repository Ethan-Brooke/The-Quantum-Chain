/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_TheRawFormAMarkDrawnBesideItsTwinRawEqualityAndASheetOfTheTwin
title: The raw form of a drawing: a mark drawn beside its twin, raw equality (two drawings differ by such pairs),
 and a sheet of the twin (one of each pair)
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 19:28 Pacific: "I would like to get more formal with a research push on
 merging the Möbius reading with the definition of the occupant. I feel like we could derive much of our input
 from that reading combined with the calculus". A direction; not a ruling. Used: the master's Drawing, once and
 omult (Def_APFOriented_OrientedMultiplicity…CandidateBasementSentence).
status: SUPPLIED definitions, of this seat's. Nothing is derived from the inputs.
statement: in words.
 1. pairDrawing: a mark drawn once beside its twin (its reverse), drawn once.
 2. RawEq: two drawings are one in the raw form when they differ by a whole-number sum of such pairs: a mark
    beside its twin is nothing, and nothing else is.
 3. IsSheet: a choice of one side of each pair, as one sheet of a two-sheeted cover is.
note: Drawings count with whole numbers, so marks side by side add: that is the calculus's space with calling set
 aside, as the installed sentence on oriented multiplicity says ("not said of the calculus, where a call made again
 is the call"). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence
import Mathlib.Algebra.Group.Subgroup.Lattice

set_option autoImplicit false

namespace APFSib.MobiusOccupant

open APFOriented

variable {X : Type*}

/-- 1. A mark drawn once beside its twin, drawn once. -/
def pairDrawing [DecidableEq X] (tw : X → X) (x : X) : Drawing X := once x + once (tw x)

/-- 2. Raw equality: two drawings differ by a whole-number sum of marks drawn beside their twins. -/
def RawEq [DecidableEq X] (tw : X → X) (c c' : Drawing X) : Prop :=
  c' - c ∈ AddSubgroup.closure (Set.range (pairDrawing tw))

/-- 3. A sheet of the twin: exactly one of each mark and its twin. -/
def IsSheet (tw : X → X) (pos : X → Prop) : Prop := ∀ x, pos x ↔ ¬ pos (tw x)

end APFSib.MobiusOccupant

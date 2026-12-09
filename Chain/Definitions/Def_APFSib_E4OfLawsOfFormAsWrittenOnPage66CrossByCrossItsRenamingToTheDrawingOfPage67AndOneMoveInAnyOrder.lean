/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-06; not gated, not reviewed)
name: APFSib_E4OfLawsOfFormAsWrittenOnPage66CrossByCrossItsRenamingToTheDrawingOfPage67AndOneMoveInAnyOrder
title: E4 of Laws of Form as written on page 66, cross by cross; the renaming that carries its eight crosses
 to the eight markers of the drawing on page 67; and one move of the circuit in any order
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-06 07:25 Pacific: "See note from builder, then proceed wit he
 suggested Spencer brown review". A direction; not a ruling. The builder's note is his MSG 113: a check of
 eightStep against Chapter 11 of Laws of Form, wire by wire. The text read: G. Spencer-Brown, Laws of Form,
 Julian Press, New York, 1972, pages 65 to 68, from the author's own copy in his library (the file the
 archive pins, sha256 1d1112350b9cf616a52bd406284f05a7fa8efe54dab6cbd37b21c005ba3928eb). The archive's
 nor2 and eightStep are used as they stand.
status: SUPPLIED definitions, of this seat's. e4Step is a transcription of a printed expression, read by eye
 and by a trace of the page's lines; that the transcription is right is a reading and is not a theorem.
 Nothing is derived from the inputs.
statement: in words.
 1. e4Step: E4 as it is written on page 66. Its eight crosses are numbered from the outermost, 0, inwards
    to the innermost, 7. Each cross is one mark over the two things written under it, in the order they
    are written. Cross 0 is over crosses 1 and 4; 1 over 2 and 3; 2 over 3 and 6; 3 over 4 and the input;
    4 over 5 and 0; 5 over 6 and 7; 6 over 7 and 2; 7 over 0 and the input.
 2. drawnAs: for each cross of E4 as written, the marker of the page 67 drawing it is, in the archive's
    numbering of that drawing.
 3. writtenAs: the other way, for each marker of the drawing the cross of E4 as written.
 4. TurnsSome: one move in any order. Some markers, at least one, each of them one the step would turn,
    take the value the step gives them; every other marker stays as it is.
note: The numbering from the outermost cross is this seat's and nothing rests on it. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that
 K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_LawsOfForm_Modulator
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace APFSib.E4AsWritten

open LawsOfForm

/-- 1. E4 as written on page 66, its eight crosses numbered from the outermost inwards. -/
def e4Step (a : Bool) (c : Fin 8 → Bool) : Fin 8 → Bool :=
  ![nor2 (c 1) (c 4), nor2 (c 2) (c 3), nor2 (c 3) (c 6), nor2 (c 4) a,
    nor2 (c 5) (c 0), nor2 (c 6) (c 7), nor2 (c 7) (c 2), nor2 (c 0) a]

/-- 2. Each cross of E4 as written, as a marker of the drawing on page 67. -/
def drawnAs : Fin 8 → Fin 8 := ![7, 5, 3, 4, 6, 1, 2, 0]

/-- 3. Each marker of the drawing on page 67, as a cross of E4 as written. -/
def writtenAs : Fin 8 → Fin 8 := ![7, 5, 6, 2, 3, 1, 4, 0]

/-- 4. One move in any order: at least one marker the step would turn takes the step's value, and every
other marker stays. -/
def TurnsSome (a : Bool) (s s' : Fin 8 → Bool) : Prop :=
  s' ≠ s ∧ ∀ i, s' i = s i ∨ s' i = eightStep a s i

end APFSib.E4AsWritten

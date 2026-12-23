/-
name: APFCalculus_ARowOfMarksTheRingOfEightMarksAndItsTurnWhenWhatItIsGivenIsCrossed
title: A row of marks, the ring of eight marks, and its turn when what it is given is crossed
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-12-21, to session EthanBrooke-01WrrBvu: 16:42, "I think we have to let the calculus unfold as
 part of the logic, unpack it and weave it in where it belongs"; 16:50, "Yes", to "Does the algebra line stay?".
 G. Spencer-Brown, Laws of Form, as typed in the archive's definitions. PROPOSED_DIFF version 9, lines C1 to C7.
status: DEFINITIONS, for the theorems of the calculus in seven lines.
statement: in words.
 1. row n: one mark and n more, side by side.
 2. turn: what the ring is given is crossed, and the ring settles on it.
 3. ring: eight sides, as the state of the eight marks.
note: Only the Laws of Form definitions are used. No input of the framework, no world and no reading is imported.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Fin.VecNotation
import Definitions.Def_LawsOfForm_Arithmetic
import Definitions.Def_LawsOfForm_Modulator

set_option autoImplicit false

namespace APFCalculus
open LawsOfForm

/-- Marks side by side: one mark and `n` more. -/
def row : Nat → Form
  | 0 => marked
  | n + 1 => .beside marked (row n)

/-- What the ring does when what it is given is crossed: it settles on the other side. -/
def turn (z : Bool × (Fin 8 → Bool)) : Bool × (Fin 8 → Bool) := (!z.1, settle eightStep (!z.1) 4 z.2)

/-- The eight marks from their eight sides. -/
def ring (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool) : Fin 8 → Bool := ![b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇]

end APFCalculus

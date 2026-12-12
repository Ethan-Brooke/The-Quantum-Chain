/-
APF Foundation Ledger — definition node (Sib, counting pass 16, 2026-12-11; not gated, not reviewed)
name: APFSib_TheLoopOfAFormWithNoTimeItsPlacesTheLegIntoEachAndWhetherItCrossesAMarkAReadingSeenOneLegAlong
title: The loop of a form, with no time in it: its places, the leg into each and whether it crosses a mark; a reading seen one leg along
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 10:12 ("no - time is not in the foundation, try harder"), on counting pass 15.
status: DEFINITIONS.
statement: Loop P: for each place the place before it on the loop and whether the leg into it crosses a mark.
 Loop.shift: a reading seen one leg further along the loop. markReEntered: f = ⟨f⟩ on its two sides, the leg into
 the outside crossing the mark, the re-entry crossing nothing. crossedOnBothLegs: f = ⟨⟨f⟩⟩. sidesAsOnePlace: the
 mark re-entered with its sides as one place. threePlacesOneMark: a loop of three places crossing one mark.
note: Six definitions. Nothing here is a time or a step: a shift is a change of standpoint along the form's own
 loop.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false

namespace APFSib.LoopOfAForm

/-- The loop of a form, with no time in it: its places, for each place the place before it on the loop, and whether
the leg into it crosses a mark. -/
structure Loop (P : Type) where
  prev : P → P
  crossesInto : P → Bool

/-- A reading of the form seen from one leg further along its loop: each place shows what the place before it
showed, crossed if the leg between them crosses a mark. -/
def Loop.shift {P : Type} (L : Loop P) (v : P → Bool) : P → Bool := fun p => xor (L.crossesInto p) (v (L.prev p))

/-- The mark re-entered, f = ⟨f⟩, on its two sides: the leg from the inside (1) to the outside (0) crosses the mark;
the leg back from the outside to the inside, the re-entry, crosses nothing. -/
def markReEntered : Loop (Fin 2) where
  prev := fun p => if p = 0 then 1 else 0
  crossesInto := fun p => decide (p = 0)

/-- A loop through the two sides crossing a mark on both legs, f = ⟨⟨f⟩⟩. -/
def crossedOnBothLegs : Loop (Fin 2) where
  prev := fun p => if p = 0 then 1 else 0
  crossesInto := fun _ => true

/-- The mark re-entered with its two sides taken as one place. -/
def sidesAsOnePlace : Loop Unit where
  prev := fun _ => ()
  crossesInto := fun _ => true

/-- A loop of three places crossing one mark. -/
def threePlacesOneMark : Loop (Fin 3) where
  prev := fun p => p - 1
  crossesInto := fun p => decide (p = 0)

end APFSib.LoopOfAForm

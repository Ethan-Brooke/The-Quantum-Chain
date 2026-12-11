/-
APF Foundation Ledger — definition node (Sib, counting pass 15, 2026-12-11; not gated, not reviewed)
name: APFSib_AFormReadInStepsPlacesEachReadingOnePlaceCrossedOrNotAsItWasTheReEnteringMarkOnItsTwoSidesAndItsSidesAsOnePlace
title: A form read in steps: places, each reading one place crossed or not as it was; the re-entering mark on its two sides; and its sides as one place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 10:07 ("no - derive this from first principals - the calls will rest on this not
 the other way around"), on counting pass 14 and the ruling of 10:01.
status: DEFINITIONS.
statement: Form P: for each place the place it reads and whether it reads it crossed. Form.step: each place takes
 the value of the place it reads, crossed or not, as it was. reEnteringMark: two places, the outside reading the
 inside crossed and the inside reading the outside as it is. sidesAsOne: the same with the two sides one place.
note: Four definitions. The reading in steps is the first principle stated in the theorem file's note.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false

namespace APFSib.FormInSteps

/-- A form read in steps: places, and for each place the place it reads and whether it reads it crossed. -/
structure Form (P : Type) where
  src : P → P
  crossed : P → Bool

/-- One step of a form: each place takes the value of the place it reads, crossed or not, as it was. -/
def Form.step {P : Type} (F : Form P) (v : P → Bool) : P → Bool := fun p => xor (F.crossed p) (v (F.src p))

/-- The re-entering mark on its two sides: the outside (0) reads the inside crossed; the inside (1) reads the
outside as it is. -/
def reEnteringMark : Form (Fin 2) where
  src := fun p => if p = 0 then 1 else 0
  crossed := fun p => decide (p = 0)

/-- The same form with its two sides taken as one place. -/
def sidesAsOne : Form Unit where
  src := fun _ => ()
  crossed := fun _ => true

end APFSib.FormInSteps

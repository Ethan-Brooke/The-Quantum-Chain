/-
name: APFVoid_AOneWayFieldThatIsAComplexAmountTimesOneWithPerpendicularHeadings
title: A one-way field that is a complex amount times one with perpendicular headings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. embed, ray, impulse, spun: a scaled field, the class, one making, and a turn.
 2. top, bot, safe: the two headings as complex numbers, and that equal or opposite headings are nought.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Analysis.Complex.Basic
import Definitions.Def_APFVoid_APreparationWithTheOriginalServiceAfterIt
import Theorems.Thm_APFVoid_with_the_reference_fixed_no_preparation_of_four_keys_with_the_service_puts_anything_at_the_second_port

set_option autoImplicit false

namespace Astra.FiveHeading093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open APFPaper6.MarkGrid (onlyAt tickField)

open APFPaper6.TwoWaysGrid (pairF zeroJ onlyAtJ)

open APFOne.TicksBeforePair (site)

open APFOne.CornerScalar (num)

open Seeker.FlightSymbol (Slice)

open Seeker.Phase126 (Valid band height axis)

open Astra.FourBranch093 (basis)

/-- A scalar multiple of a one-way field with the native alternating real/imaginary axes. -/
def embed (u : Slice) : TwoWaysGrid.JField := fun p q => if p = site then (u q,⟨0,0,0,0⟩) else zeroJ

def ray (u : Slice) : Prop := ∃ (c : ℤ × ℤ) (v : Slice) (t : ℤ),
  u = (fun p => num c (v p)) ∧ Valid t (embed v)

def impulse (p : V3) (s : Bool) (c : ℤ × ℤ) : Slice := fun q => num c (onlyAt p (basis s) q)

def spun (u : Slice) : Slice := fun p => turnInPlace uTurn (u p)

def top (x : Num4) : ℂ := ⟨x.r,x.x⟩

def bot (x : Num4) : ℂ := ⟨x.y,x.z⟩

def safe (x : Num4) : Prop := (top x = bot x → top x = 0) ∧ (top x = -bot x → top x = 0)

end Astra.FiveHeading093

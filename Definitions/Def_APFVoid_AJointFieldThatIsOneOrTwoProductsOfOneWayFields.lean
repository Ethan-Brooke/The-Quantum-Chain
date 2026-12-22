/-
name: APFVoid_AJointFieldThatIsOneOrTwoProductsOfOneWayFields
title: A joint field that is one or two products of one-way fields
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. masked: the class.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_AOneWayFieldThatIsAComplexAmountTimesOneWithPerpendicularHeadings
import Theorems.Thm_APFVoid_a_field_from_one_making_has_its_two_headings_on_perpendicular_axes_so_equal_or_opposite_headings_are_both_nought

set_option autoImplicit false

namespace Astra.FiveMasks093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open APFOne.WriterBoundary (addField)

open APFPaper6.TwoWaysGrid (JField pairF madeF madeFirstF madeSecondF madePairF onlyAtJ zeroJ tickFirst tickSecond)

open APFOne.TicksBeforePair (site)

open Seeker.FlightSymbol (Slice)

open Astra.FourBranch093 (basis)

open Astra.FiveHeading093 (ray impulse spun)

def masked (F : JField) : Prop :=
  (∃ u v, F = pairF u v ∧ (ray u ∨ ray v)) ∨
  ∃ u v a b, F = addField (pairF u v) (pairF a b) ∧ ray u ∧ ray v ∧ ray a ∧ ray b

end Astra.FiveMasks093

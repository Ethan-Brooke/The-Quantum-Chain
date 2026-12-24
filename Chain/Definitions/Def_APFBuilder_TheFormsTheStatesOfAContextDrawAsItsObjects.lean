/-
name: APFBuilder_TheFormsTheStatesOfAContextDrawAsItsObjects
title: The forms the states of a context draw as its objects
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, K1 of the forms themselves (Closet builder/669), 23 December 2026, on the advice of Auditor 313 and after her Object313, which stays private. Carried under record 196.
status: definitions only.
statement: in words.
 Defined here: OneForm, Object, drawn. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_K1_on_every_occupant_of_B06_in_held_rings_holds_with_one_premise_about_objects_that_what_the_algebra_of_the_mark_makes_one_form_is_one_object_and_B01_nowhere_in_it

set_option autoImplicit false

namespace APFBuilder.OfTheForms

open APFBuilder.AnyObject

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1FromTheTable

open APFSib.HeldRingWorld (Rd)

open APFBuilder.K1Closed APFBuilder.K1Families APFSib.K1Experiments APFAuditor.Direct279 APFAuditor.List273 APFBuilder.K1Bound

open LawsOfForm APFBuilder.StatesAsForms

variable {X : Type*} {N : ℕ}

/-- Two states draw one form, by the algebra of the mark. -/
def OneForm (rings : X → Outs (N + 1)) (x y : X) : Prop := Algebra (formOf (rings x)) (formOf (rings y))

/-- **An object:** a form that some state draws, taken with all that is one form with it. -/
def Object (rings : X → Outs (N + 1)) := Quot (OneForm rings)

/-- The object a state is. -/
def drawn (rings : X → Outs (N + 1)) (x : X) : Object rings := Quot.mk _ x

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

end APFBuilder.OfTheForms

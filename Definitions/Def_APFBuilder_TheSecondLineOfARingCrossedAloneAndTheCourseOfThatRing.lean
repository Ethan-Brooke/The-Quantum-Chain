/-
name: APFBuilder_TheSecondLineOfARingCrossedAloneAndTheCourseOfThatRing
title: The second line of a ring crossed alone and the course of that ring
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 25 December 2026, for the seven cases that fail in the book The Quantum Chain, stated as the pull-back seat asked (25 December, 18:07). Carried on the author's word of 25 December, 18:25 ("Yes"), given for when the Auditor had passed it. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: passAlone, alone. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_In_a_form_of_rings_and_movers_drawn_in_marks_each_crossing_settles_again_and_it_knocks_one_ring_or_moves_the_rings_as_its_mover_says_and_nothing_else

set_option autoImplicit false

namespace APFSib.TheMoverDrawn

variable {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N))

/-- the second line alone crossed, the first at rest -/
def passAlone (ℓ : Name N m) : Lines N m := ⟨fun _ => false, fun k => decide (k = ℓ)⟩

/-- one ring of a settled page, with its second line crossed alone, and the first mover that follows it -/
def alone (p : Out) (t : ℕ) : Ring × Lift := (pair false true)^[t] (ringRest p, liftRest p)

end APFSib.TheMoverDrawn

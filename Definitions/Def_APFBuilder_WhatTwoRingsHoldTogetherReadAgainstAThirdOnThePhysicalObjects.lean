/-
name: APFBuilder_WhatTwoRingsHoldTogetherReadAgainstAThirdOnThePhysicalObjects
title: What two rings hold together, read against a third, on the physical objects
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 21 December 2026 (MSG builder 610), on the author's "yes" of 22:27 (record 250) and
 Sib 656 to 658; research, carried under record 196.
status: definitions only.
statement: in words.
 1. together: the pair of rings 1 and 2, read against ring 0, on the physical objects of a context of three rings. alone: the
    physical objects of a context of two rings.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheInputOfARingAndTheWireThatDrawsOneRingOverTheOther
import Definitions.Def_APFAuditor_OneRingsKnockTheNoughtJointAndThePairOfSignsReadAgainstAReferenceRing
import Theorems.Thm_APFBuilder_the_old_lists_side_of_a_place_is_told_by_nothing_whether_two_sides_are_alike_is_told_and_drawing_one_ring_over_the_other_is_no_hold
import Theorems.Thm_APFAuditor_two_rings_read_only_against_each_other_have_no_signed_joint_that_each_rings_own_knock_turns_a_quarter_and_two_rings_read_against_a_third_have_one

set_option autoImplicit false

namespace APFBuilder.OccupantRebuilt

open APFPaper1.Continuation APFB06 APFPaper6.TurnRule3 APFPaper6.TwoWays APFAuditor.Home275

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFSib.HeldRingWorld (Hold Rd)

section Pair

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

/-- What rings 1 and 2 hold together, read against ring 0, on the physical objects of a context of three rings: the
Auditor's value of the four listed readings. -/
def together (s : APFB01.PhysicalState (CtM m eps C 2)) : Joint2 := value fun o => rdM m eps C hC 2 o s

/-- Two rings with nothing to be read against: only the two readings of the one against the other are on the list. -/
abbrev alone : Type := APFB01.PhysicalState (CtM m eps C 1)

end Pair

end APFBuilder.OccupantRebuilt

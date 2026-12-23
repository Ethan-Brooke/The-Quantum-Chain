/-
name: APFAuditor_ARunThatComesBackAtFourAndNotAtTwoAndAReadingThatFollowsTheRing
title: A run that comes back at four and not at two, and a reading that follows the ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (251, 253, 255, 256 and 257), Closet branches auditor/251 to auditor/257, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. PairLaw: a rule for two that adds. Four: some start comes back at four and not at two.
 2. Raw, OnRing: a drive with eight marks, and a reading that follows the settled ring for its four knocks.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFCalculus_the_calculus_of_the_inputs_in_seven_lines_from_the_Laws_of_Form_definitions_alone_and_no_reading_it_keeps_counts_marks_or_tells_which_was_drawn_first
import Definitions.Def_APFSib_ThreeAtOnePlaceTheLastTwoJoinedFirstAndWhatTwoHoldAsHeldRings
import Theorems.Thm_APFSib_which_joined_first_is_no_fact_says_as_much_as_the_product_and_under_the_opposite_rule_the_first_shows

set_option autoImplicit false

namespace Auditor255

open APFSib.Liar APFSib.Joining APFCalculus LawsOfForm

abbrev G := GaussianInt

abbrev PairLaw := GaussianInt →+ GaussianInt →+ GaussianInt

def Four (f : G → G) : Prop :=
  ∃ x, f (f (f (f x))) = x ∧ f (f x) ≠ x

abbrev Raw := Bool × (Fin 8 → Bool)

/-- A source binding on four cuts only. The reading may ignore all but
    the distinction of the initial state from the opposite one. -/
def OnRing (f : G → G) : Prop :=
  ∃ (p : Raw) (read : Raw → G), eightStep p.1 p.2 = p.2 ∧
    read (turn (turn p)) ≠ read p ∧
    read (turn p) = f (read p) ∧
    read (turn (turn p)) = f (read (turn p)) ∧
    read (turn (turn (turn p))) = f (read (turn (turn p))) ∧
    read (turn (turn (turn (turn p)))) = f (read (turn (turn (turn p))))

end Auditor255

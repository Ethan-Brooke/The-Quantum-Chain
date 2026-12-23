/-
name: APFAuditor_TheRingsBothOwnAndAReaderThatPrivateRingsDoNotMove
title: The rings both own and a reader that private rings do not move
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 302 (Closet auditor/302), 23 December 2026, 14:23, her answer to Sib 673 and builder 647 and 648. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: shared, Access. For one bank with one calibration.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AReadingOfWhatTwoHoldTogether
import Definitions.Def_APFAuditor_AFixedReaderOfRingsWithOwnersThatPrivateRingsDoNotMove
import Theorems.Thm_APFSib_If_what_two_hold_together_is_only_the_rings_that_both_own_a_turn_of_either_is_one_and_the_same_turn_for_any_reader_and_with_what_is_read_adding_P10s_two_sentences_follow
import Theorems.Thm_APFAuditor_If_a_ring_that_is_ones_alone_cannot_move_the_answer_any_fixed_reader_gives_the_same_for_a_turn_of_either_and_with_both_family_laws_the_pairs_of_the_two_numbers

set_option autoImplicit false

namespace APFAuditor.Shared302

open APFAuditor.Paths300 APFAuditor.Tests301 APFAuditor.Read301

open APFSib.WhoseRing APFSib.HoldTogether APFSib.PutTogether APFSib.ThisIsAdditivity

variable {n : ℕ} {G V W : Type}

variable (a b : Fin n → Bool) (z : Fin n → Hist → Stand)

variable (read : (Fin n → Stand) → G)

def shared (h : Hist) : {i : Fin n // a i = true ∧ b i = true} → Stand := fun i => z i.val h

/-- The actual premise of Bank.access, including rings owned by neither. -/
def Access : Prop :=
  ∀ h t, (∀ i, a i = b i → z i h = z i t) →
    read (fun i => z i h) = read (fun i => z i t)

end APFAuditor.Shared302

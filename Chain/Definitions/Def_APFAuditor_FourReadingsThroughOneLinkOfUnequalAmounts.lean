/-
name: APFAuditor_FourReadingsThroughOneLinkOfUnequalAmounts
title: Four readings through one link of unequal amounts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 262 and 263, Closet branches auditor/262-e18ec1de and auditor/263-d26e65bc, 21 December 2026; private
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. seed: the number of a ring settled at 00. unequal: P7's condition on a link's oriented multiplicities.
 2. routes: a link's action taken before the pairing, on the first, the second or both, against the action after it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_with_each_link_acting_as_its_number_the_circles_end_needs_no_walking_back_and_on_a_reversing_link_the_mirrored_back_hop_is_not_the_walk_back_of_the_hop_forward

set_option autoImplicit false

namespace Auditor262

open APFOccupant.AnyRings APFOriented

abbrev Z := GaussianInt

abbrev Pair := Z →+ Z →+ Z

def seed : Z := ⟨1,1⟩

def unequal (t : WayN 1 → ℤ) :=
    omult oppN t (0, false, false) ≠ 0 ∧ omult oppN t (0, false, true) ≠ 0 ∧
    omult oppN t (0, false, false) ≠ omult oppN t (0, false, true) ∧
    omult oppN t (0, false, false) ≠ -omult oppN t (0, false, true)

/-- Only ONE link. The three equalities compare moving its action
    through this contact at the one settled input. -/
def routes (B : Z → Z → Z) (L : Z → Z) :=
    B (L seed) seed = L (B seed seed) ∧
    B seed (L seed) = L (B seed seed) ∧
    B (L seed) (L seed) = L (L (B seed seed))

end Auditor262

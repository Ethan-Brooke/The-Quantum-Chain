/-
name: APFSEO_TwoRingsOutputsSideBySideAndATimingThatKeepsTheirRelativePhase
title: Two rings outputs side by side and a timing that keeps their relative phase
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can re-entry distinguish an occupant's own motion from intervention?" (Closet apf-seo/mobius-own-motion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: pair, PreservesPhase. Said of every two settled starts.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheStepThatTakesOneRingOnAndTheOtherBackAndTheTwoTimedWires
import Definitions.Def_APFSEO_TheRingsOwnSymmetryAndTheThreeKindsOfTiming
import Theorems.Thm_APFSEO_After_a_paid_service_one_free_wire_brings_the_two_rings_on_together_and_another_turns_the_second_back_with_the_same_crossings_the_same_whole_bill_and_the_task_kept
import Theorems.Thm_APFSEO_A_fixed_timing_that_settles_a_ring_from_every_start_and_crosses_its_input_goes_one_on_or_one_back_or_undoes_itself_in_two_and_re_entry_at_every_second_return_tells_the_last

set_option autoImplicit false

namespace OwnMotion

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open ReentryStudy RawRotation

open APFSib.Basement (ReEnters)

def pair (x y : St) : PairState := fun p =>
  (if p.1 = 0 then x else y).2 (if p.2 then 7 else 3)

def PreservesPhase (ds : List ℕ) :=
  ∀ x y, held x → held y →
    relative (pair (cycleAt ds x) (cycleAt ds y)) = relative (pair x y)

end OwnMotion

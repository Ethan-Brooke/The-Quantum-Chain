/-
name: APFSEO_AnOutcomeThatSomeOneTimingGivesOnBothRings
title: An outcome that some one timing gives on both rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can re-entry distinguish an occupant's own motion from intervention?" (Closet apf-seo/mobius-own-motion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Shared. The timing must settle every start and make the second mark re-enter.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TwoRingsOutputsSideBySideAndATimingThatKeepsTheirRelativePhase
import Theorems.Thm_APFSEO_Two_rings_that_each_finish_one_crossing_keep_their_relative_phase_whatever_their_delays_and_a_common_timing_keeps_it_exactly_when_it_is_not_its_own_undoing

set_option autoImplicit false

namespace OwnMotion

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open RawRotation ReentryStudy WireCheck

open Seeker.Dispatch (Room)

open APFOne Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open Seeker.Domain089 Seeker.Price086

/-- A candidate common origin of an input-output transition. -/
def Shared (z : Mem) (out : PairState) : Prop :=
  ∃ ds, Returns ds ∧ (∃ v, held v ∧ secondWave (cycleAt ds) v) ∧
    pair (cycleAt ds (bank z 0)) (cycleAt ds (bank z 1)) = out

end OwnMotion

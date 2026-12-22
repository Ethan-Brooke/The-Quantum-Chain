/-
name: APFSib_AQuarterTurnTakenSomeTimesAsANumberAndARingKnockedThatOften
title: A quarter turn taken some times, as a number, and a ring knocked that often
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. quarter: i to the number of turns, round four. turned: one ring's tally knocked that many times.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheUnorderedPairsOfTwoCountsOfQuarterTurnsTheirTotalAndOneLap
import Definitions.Def_APFBuilder_TwoOccupantsAtOnePlaceTheOneCarriedAcrossTheOther
import Theorems.Thm_APFBuilder_read_on_the_unordered_pairs_a_covariant_reading_of_two_counts_is_the_total_with_the_mirror_it_is_the_difference_and_there_is_no_third
import Theorems.Thm_APFBuilder_with_a_link_that_carries_what_the_one_occupant_holds_the_joint_is_the_product_and_the_pairing_on_file_and_from_the_far_end_the_two_are_opposite

set_option autoImplicit false

namespace APFSib.OnTheStrip

open Builder.Fold571 Builder.CarriedAcross596 APFOccupant.AnyRings APFOccupant.Crossings

/-- A quarter turn taken `a` times, as a number. -/
def quarter (a : Q) : GaussianInt := iG ^ a.val

/-- One occupant's ring knocked `a` times. -/
def turned {n : ℕ} (a : Q) (t : WayN n → ℤ) : WayN n → ℤ := knockedN^[a.val] t

end APFSib.OnTheStrip

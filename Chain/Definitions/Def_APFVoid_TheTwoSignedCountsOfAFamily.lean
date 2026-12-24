/-
name: APFVoid_TheTwoSignedCountsOfAFamily
title: The two signed counts of a family
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 039, two families and one measured answer on 096 (Closet void/two-families-096), 23 December 2026, 14:34. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: R, I, twin. They stand in the proof and not in the run.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_On_one_original_launch_the_answer_for_two_families_adds_in_each_cancels_in_each_passes_both_comparisons_and_leaves_nothing_of_either_member_alone

set_option autoImplicit false

noncomputable section

namespace Astra.JointCounts096

open APFPaper1.Continuation APFOne

open JointReading096 (Family J grid finalRoom score)

open TwoInputs096 (Phase answer)

/-- These counts describe the inputs only in the proof. They are not instructions
    in the preparation, the accepted flight or the terminal decoder. -/
def R (a : Family) : ℤ := (a.count 0 : ℤ) - a.count 2

def I (a : Family) : ℤ := (a.count 1 : ℤ) - a.count 3

variable (C : NNReal) (ok : 4≤cap C gTwo) (n m : ℕ)

include ok

def twin : Family → Family
  | [] => []
  | x::xs => -x :: (1-x) :: twin xs

end Astra.JointCounts096

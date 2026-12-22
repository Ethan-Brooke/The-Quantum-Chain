/-
name: APFVoid_TheTwoSumsAsArraysAndOneSourceForEachProduct
title: The two sums as arrays, and one source for each product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original keeper requires of the two reference sums, Closet 3c1fa86c9, void/reference-duty-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. sum: the first turned array added to itself, or to the second.
 2. representative: one source with a given product.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_on_the_room_reached_from_the_original_launch_the_pair_of_labels_and_the_two_sums_with_a_kept_reference_are_two_tests_each_run_and_paid

set_option autoImplicit false

namespace Astra.SumCommon316

open APFSib.JointSheets APFSib.TwoSums

open Seeker.Meet317 (port)

open Seeker.Dispatch (Room)

open Seeker.Domain089 (context89)

open Seeker.Sheet222

def sum (o : Bool) (A : JointM) := knockFirst A + turned o A

/-- A canonical representative for a given product reading of the source. -/
def representative (z : GaussianInt) : JointM := !![z.re,z.im;0,0]

end Astra.SumCommon316

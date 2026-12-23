/-
name: APFVoid_ThreeContactsTakenOneWayRoundATriangle
title: Three contacts taken one way round a triangle
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange and the cancellation it leaves, Closet de82b6d55, void/exchange-cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 lap: three contacts taken in order round a triangle. a352, b352: two of the Seeker's headings.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_AnArrayWithItsExchangeAddedAndTheSkewAndTheDiagonalRest
import Theorems.Thm_APFVoid_a_reading_that_respects_exchange_answers_one_of_the_two_rests_and_the_other_is_left_which_one_knock_of_the_first_member_makes

set_option autoImplicit false

namespace Astra.ExchangeCancel316

open APFSib.JointSheets Seeker.Meet317 Astra.Cancel316

-- Seeker 352's three directed contacts in aligned coordinates.

def lap (a b c : GaussianInt) : JointM := pairM a b + pairM b c + pairM c a

def a352 : GaussianInt := ⟨1,1⟩

def b352 : GaussianInt := ⟨-1,1⟩

end Astra.ExchangeCancel316

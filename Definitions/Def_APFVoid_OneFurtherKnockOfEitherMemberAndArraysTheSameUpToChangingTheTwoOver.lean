/-
name: APFVoid_OneFurtherKnockOfEitherMemberAndArraysTheSameUpToChangingTheTwoOver
title: One further knock of either member, and arrays the same up to changing the two over
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 next: a knock of the named member. exchanged: the same array, or the same with the two members changed over, with its test.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_from_both_original_launches_knocks_can_be_done_after_the_keeper_on_a_pair_and_its_exchange_just_when_the_same_wire_does_them_everywhere

set_option autoImplicit false

namespace Astra.StripReturn316

open APFSib.JointSheets Seeker.Keep233 Astra.ExchangeMates316

/-- Each lift advances one named occupant by its actual strip round. -/
def next (second : Bool) (A : JointM) : JointM :=
  if second then knockSecond A else knockFirst A

def exchanged (A B : JointM) : Prop := A = B ∨ A = B.transpose

instance (A B : JointM) : Decidable (exchanged A B) := by
  unfold exchanged
  infer_instance

end Astra.StripReturn316

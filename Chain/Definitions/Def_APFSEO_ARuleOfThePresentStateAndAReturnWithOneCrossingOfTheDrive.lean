/-
name: APFSEO_ARuleOfThePresentStateAndAReturnWithOneCrossingOfTheDrive
title: A rule of the present state and a return with one crossing of the drive
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Common rotation of the raw form" (Closet apf-seo/time-common-rotation-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: allowed, once, clean, standard. A step may do nothing, cross the drive or refresh any gates.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_OneWireRepeated
import Theorems.Thm_APFSEO_After_a_paid_service_the_self_timed_wire_gives_one_common_turn_at_every_fifth_use_on_both_original_launches_and_beside_it_the_way_back_is_allowed_at_the_same_whole_bill

set_option autoImplicit false

namespace RawOrbit

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion CompletionStudy

/-- A local move may do nothing, flip the drive, or refresh any subset.
    There is no wait rule and no scheduler parameter. -/
def allowed (u v : St) : Prop :=
  v = flip u ∨ (v.1 = u.1 ∧ LocalUpdate u.1 u.2 v.2)

/-- A settled return with a single change of drive. Waiting is allowed.
    No gate order, length, direction of turn or specific phase is requested. -/
def once (f : St → St) (a : St) : Prop :=
  ∃ n : ℕ, held (f^[n] a) ∧ (f^[n] a).1 ≠ a.1 ∧
    ∀ i j : ℕ, i ≤ j → j ≤ n → (f^[i] a).1 ≠ a.1 → (f^[j] a).1 ≠ a.1

def clean (f : St → St) := ∀ a, held a → once f a

def standard (f : St → St) := ∀ a, held a → ∀ n : ℕ, f^[n] a = tick^[n] a

end RawOrbit

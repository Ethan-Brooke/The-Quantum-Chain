/-
name: APFSib_AnswersReusableUnderTheNextTurnAndADutyThatNamesOneMemberAtATime
title: Answers reusable under the next turn, and a duty that names one member at a time
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Reusable: equal answers stay equal under the same next turn. Duty: one query answers for either, the partner at rest.
 2. Show, ringShow, Lit, swapped: what a ring shows after some turns, the signs that must be lit, and the other order.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Definitions.Def_APFSib_TheTwoKnocksAsStepsTheJointReadingsAsMapsAndTheSettingsOfTwoCounters
import Definitions.Def_APFBuilder_OneRawBlockOfTwoMembersTheTwoKnocksTheTwoReadingsAndAJointOntoOnePlane
import Theorems.Thm_APFSib_on_one_raw_block_the_minimal_predictor_of_a_joint_in_one_sense_has_the_products_as_its_states_and_does_not_see_the_hand
import Theorems.Thm_APFBuilder_a_joint_of_one_raw_block_read_onto_one_plane_takes_the_two_knocks_as_one_turn_or_as_opposite_turns_and_is_the_product_or_the_conjugate

set_option autoImplicit false

namespace APFSib.IdleDuty

open APFSib.PredictorAt21Dec

/-- Equal answers stay equal under the same next turn. -/
def Reusable {O : Type} (f : Setting → O) : Prop :=
  ∀ a x y, f x = f y → f (advance a x) = f (advance a y)

/-- **The duty.** One query `q` answers for either member, the partner at rest, with that member's own
answer `own n` after `n` turns. -/
def Duty {O Z : Type} (f : Setting → O) (own : ZMod 4 → Z) (q : O → Z) : Prop :=
  (∀ a, q (f (a, 0)) = own a) ∧ ∀ b, q (f (0, b)) = own b

/-- What a ring shows: its two signs. -/
abbrev Show := Bool × Bool

/-- What one ring shows after `n` turns from 00: 00, 10, 11, 01. -/
def ringShow (n : ZMod 4) : Show := (decide (n = 1 ∨ n = 2), decide (n = 2 ∨ n = 3))

/-- Every sign that the member's own ring would show lit is lit in `s`. Nothing is said of the dark. -/
def Lit (n : ZMod 4) (s : Show) : Prop :=
  ((ringShow n).1 = true → s.1 = true) ∧ ((ringShow n).2 = true → s.2 = true)

instance (n : ZMod 4) (s : Show) : Decidable (Lit n s) := by unfold Lit; infer_instance

/-- The two outputs read in the other order. -/
def swapped (s : Show) : Show := (s.2, s.1)

end APFSib.IdleDuty

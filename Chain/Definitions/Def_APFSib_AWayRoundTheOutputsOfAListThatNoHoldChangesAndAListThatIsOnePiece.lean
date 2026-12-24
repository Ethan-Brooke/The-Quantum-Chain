/-
name: APFSib_AWayRoundTheOutputsOfAListThatNoHoldChangesAndAListThatIsOnePiece
title: A way round the outputs of a list that no hold changes and a list that is one piece
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, call 8 and record 193 tested (Closet sib/Research/Held_rings_tested_2026-12-23 and What_a_hold_is_2026-12-23), 23 December 2026, 17:55 and 18:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: WayRound, OnePiece, knockTable. Both said of real tables.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Tactic.LinearCombination
import Definitions.Def_APFSib_AKnockThatDoesNothingOrTurnsEveryOutputOver
import Theorems.Thm_APFSib_A_list_of_outputs_with_a_common_knock_is_held_rings_exactly_when_no_reading_but_a_plain_number_stands_still_through_every_hold_and_its_knock_done_twice_is_not_nothing

set_option autoImplicit false

namespace APFSib.RingsFromTheKnock

open APFSib.MobiusOccupant.ContextHoldReach

variable {S : Type*}

/-- **A way round** the outputs: a reading of two of them in order, which is the opposite when they are read in the other order;
it is not nothing, and no hold changes it. -/
def WayRound (π : Equiv.Perm S) (s : S → Bool) (A : S → S → ℝ) : Prop :=
  (∀ p q, A p q = -A q p) ∧ (∃ p q, A p q ≠ 0) ∧ NoHoldChanges π s A

/-- One piece: every reading alike both ways that no hold changes is only a number. -/
def OnePiece (π : Equiv.Perm S) (s : S → Bool) : Prop :=
  ∀ A : S → S → ℝ, (∀ p q, A p q = A q p) → NoHoldChanges π s A → OnlyANumber A

/-- The rings' knock, read as a table: from each output to the one it comes from, with its sign. -/
noncomputable def knockTable [DecidableEq S] (π : Equiv.Perm S) (s : S → Bool) (p q : S) : ℝ := if π p = q then sg (s p) else 0

end APFSib.RingsFromTheKnock

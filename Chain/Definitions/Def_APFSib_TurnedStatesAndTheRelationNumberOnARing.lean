/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-26; not gated, not reviewed)
name: APFSib_TurnedStatesAndTheRelationNumberOnARing
title: A state of equal shares turned by an angle, the state with both parts alike, and the relation number of pass 143's family on a ring of n + 1 places
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: moved unchanged out of
 Thm_APFSib_the_first_part_of_the_continuity_clause_typed_for_the_turns_made_by_running_the_rule_so_the_clause_holds_to_any_fineness_on_that_family,
 for the gate's hygiene (builder pass 222, section 6).
status: Definitions only. SUPPLIED: the step 8 pi / (n + 1) is pass 143's.
statement: in words.
 1. turnedBy phi: the state of equal shares with component B turned by phi from component A.
 2. bothAlike: the state with both parts alike.
 3. relOnRing theta0 n j: the relation number of pass 143's family on a ring of n + 1 places after j cycles,
    the turn between moving by 8 pi / (n + 1) each cycle.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFPaper5_K3_MarkOfHeld
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

namespace APFSib.OurCarrier

open APFPaper5.K3 Real

/-- A state of equal shares, component B turned by `phi` from component A. -/
noncomputable def turnedBy (phi : ℝ) : Held2 := ⟨1, 0, cos phi, sin phi⟩

/-- The state with both parts alike. -/
def bothAlike : Held2 := ⟨1, 0, 1, 0⟩

/-- The relation number of pass 143's family on a ring of `n + 1` places: the turn between moves by
`8 pi / (n + 1)` each cycle. -/
noncomputable def relOnRing (theta0 : ℝ) (n : ℕ) (j : ℤ) : ℝ :=
  (1 + cos (theta0 + j * (8 * π / ((n : ℝ) + 1)))) / 2

end APFSib.OurCarrier

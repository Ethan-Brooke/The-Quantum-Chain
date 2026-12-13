/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 158
name: APFSeeker_TheMarkFieldForFieldContributionsAndSourceChanges
title: Mark field in the field contributions and source changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 158, MarkField158.lean and its original source and build records.
statement: Sib's actual finite family of settled two-modulator contexts, with its cardinality fixed.
-/
import Theorems.Thm_APFSeeker_the_offer_statements_for_native_relay_on_a_fixed_flight
import Theorems.Thm_APFSib_a_field_of_families_the_field_of_marks_is_its_case_of_one_member_at_each_point_row_372s_end_holds_for_it_and_which_fields_of_numbers_are_in_step_with_one

set_option autoImplicit false

open APFPaper6 APFPaper6.TurnRule3

open APFOne.TicksBeforePair (site)

open APFMark.Inside (modulator readsCell)

open APFSib.UnitWays APFOne.FamilyAtAPoint

open Seeker.Signal152 (delivered)

open Seeker.TwoHomes145 (remote)

namespace Seeker.MarkField158

/-- One of the two four-integer parts of the original joint field, at specified sites. -/
def part (first : Bool) (v : TwoWays.Joint2) : Num4 := if first then v.1 else v.2

/-- Sib's actual finite family of settled two-modulator contexts, with its cardinality fixed. -/
def represented (N : ℕ) (v : Num4) : Prop :=
  ∃ fam : Family, fam.length = N ∧
    (∀ c ∈ fam, APFPaper5.K1.SideAndRing.held (readsCell c.1) ∧
      APFPaper5.K1.SideAndRing.held (readsCell c.2)) ∧ numT (tallyOf fam) = v

end Seeker.MarkField158

/-
name: APFSEO_OneUnstableGateAndARuleThatCrossesTheInputOnlyWhenOneResponseOpens
title: One unstable gate and a rule that crosses the input only when one response opens
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Does a crossing have to wait for the previous one to finish?" (Closet apf-seo/mobius-completion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: flip, refresh, change, single, uniqueResponse, quietOrSingle, singleDec, optionAt, tick. The rule goes by the present state.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AnOutcomeThatSomeOneTimingGivesOnBothRings
import Theorems.Thm_APFSEO_A_test_on_what_comes_out_of_a_paid_service_rules_out_that_both_rings_went_by_one_timing_and_passes_when_they_did_though_passing_names_no_cause

set_option autoImplicit false

namespace CompletionStudy

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

def flip (z : St) : St := (!z.1,z.2)

def refresh (z : St) : St := (z.1,eightStep z.1 z.2)

def change (z : St) (y : Gates) := LocalUpdate z.1 z.2 y ∧ y ≠ z.2

def single (z : St) := ∃ i, sole z.1 z.2 i

def uniqueResponse (z : St) := ∃! y, change z y

def quietOrSingle (z : St) := held z ∨ single z

instance singleDec (z : St) : Decidable (single z) := by unfold single; infer_instance

/-- Local gate updates are always available. A feedback event is offered
    only if it opens exactly one possible nontrivial local response. -/
def optionAt (z u : St) :=
  (u.1 = z.1 ∧ change z u.2) ∨ (u = flip z ∧ uniqueResponse u)

def tick (z : St) := if held z then flip z else refresh z

end CompletionStudy

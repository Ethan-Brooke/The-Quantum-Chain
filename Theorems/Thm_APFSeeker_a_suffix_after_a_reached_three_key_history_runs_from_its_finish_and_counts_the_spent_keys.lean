/-
APF Foundation Ledger — theorem candidate, 2026-12-10.
name: APFSeeker_a_suffix_after_a_reached_three_key_history_runs_from_its_finish_and_counts_the_spent_keys
title: After a reached three-key history the next word must run from the actual finish and fit the union of the spent keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, whole-resource admission; Builder row 611, original execution endpoint and charge of an append; row 612, the selected 097 representative.
status: Conditional on the displayed execution and its exact set of charged keys in the original OneWorld.
statement: A suffix at any typed endpoint is available after the prefix exactly when it runs from the reached state and their resource union fits the original capacity.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends

set_option autoImplicit false

namespace Seeker.Ring109

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight
open Seeker.Dispatch (keys)

/-- Once a prefix has run, its actual finish determines where the next word
can run. The two words share a ledger and charge an overlapping key once. -/
theorem suffixAfterThreeKeys (C : NNReal) {m : Ctx} (p : Word Fr gTwo m)
    {x : St gTwo} {y : St m} (run : Executes step p x y) (paid : charge p = keys)
    {h : Ctx} (u : Word Fr m h) :
    InClass C gTwo x ⟨h,p.append u⟩ ↔
      (∃ z, Executes step u y z) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  have cost : charge (p.append u) = keys ∪ charge u := by rw [charge_append, paid]
  constructor
  · rintro ⟨⟨z, both⟩, budget⟩
    obtain ⟨t, pre, tail⟩ := (executes_append step _ _ _ _).mp both
    have eq : t = y := (Seeker.Pair083.reached83 p pre).symm.trans (Seeker.Pair083.reached83 p run)
    subst t
    change calibration gTwo (charge (p.append u)) ≤ cap C gTwo at budget
    rw [cost] at budget
    exact ⟨⟨z,tail⟩, budget⟩
  · rintro ⟨⟨z,tail⟩, budget⟩
    refine ⟨⟨z,(executes_append step _ _ _ _).mpr ⟨y,run,tail⟩⟩, ?_⟩
    change calibration gTwo (charge (p.append u)) ≤ cap C gTwo
    rwa [cost]

end Seeker.Ring109

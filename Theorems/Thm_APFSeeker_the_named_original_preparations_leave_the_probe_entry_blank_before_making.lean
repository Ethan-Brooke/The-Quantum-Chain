/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_named_original_preparations_leave_the_probe_entry_blank_before_making
title: Freshness of the fourth address on the named trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, original service and Seeker 116 and 117.
status: On the supplied original world and its two named starting preparations.
statement: The three routes keep both side entries of the second way. In the named original histories both are blank before the test.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheFourthAddressAndItsNativeRead
import Theorems.Thm_APFSeeker_the_first_extra_key_separates_the_two_reached_histories_exactly_when_the_whole_budget_allows_four

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFOne.TicksBeforePair (site)
open Seeker.Reuse116 (finish Route)
open Seeker.Dispatch (Room)
open Seeker.Derivation (flatFinish)
open Seeker.Contact (Memory)
namespace Seeker.Fresh119

/-- Each route leaves the indicated single-way book entry as it was. -/
theorem entryBefore (y : Room) (b : Bool) (r : Route) (q : V3) (s : Bool) :
    (finish b r y).1.1 (TiedGrid.wayRec false (0,0) q s) =
      y.1.1 (TiedGrid.wayRec false (0,0) q s) := by
  cases b <;> cases r <;> rfl

theorem namedSidesBlank (m : Memory) (b : Bool) (r : Route) (q : V3) (s : Bool) :
    (finish b r (flatFinish m)).1.1 (TiedGrid.wayRec false (0,0) q s) = false := by
  rw [entryBefore]
  rfl

theorem namedBlank (m : Memory) (b : Bool) (r : Route) (q : V3) :
    Seeker.Record119.bit q (finish b r (flatFinish m)) = false :=
  namedSidesBlank m b r q true

end Seeker.Fresh119

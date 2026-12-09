/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-06; not gated, not reviewed)
name: APFPaper5_K2_under_record_122_the_knock_is_a_hold_the_occupants_own_step_of_re_entry_it_comes_back_in_four_and_three_knocks_undo_it
title: Under record 122 the knock is a hold, the occupant's own step of re-entry; it comes back in four, and
 three knocks undo it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-06 09:20 Pacific: "I rule that a hold is the
 occupant's own step of re-entry" (record 122), typed as a run of knocks (row 454). The end it restates: the
 builder's file of 4 December (the K2 end), "against the overlap's table the knock is a hold", which used the hold
 of 14 November 11:33, 15 November 13:23, 16 November 15:09 and 16:41. The author to this seat, 10:36:
 "proceed", to the restating of that end and the recount (MSG 122, point 3).
status: PROVED. No definition is added. Said of the knock on a place's two outputs and runs of it.
statement: in words. The knock is a hold: one knock is a run of knocks. It comes back in four, and three
 knocks undo one.
note: What it shows. Under record 122 the K2 end, "the knock is a hold", holds by the ruling itself, and its
 way back and its return in four are theorems. It no longer uses the hold as typed before, so the rulings
 that made that hold (14 November 11:33, 15 November 13:23, 16 November 15:09 and 16:41) are not behind it.
 They are not lost: row 454 shows them of every run of knocks, the table on a condition. This is one ruling
 standing in for four, not a derivation from the inputs. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_K2_a_hold_is_a_run_of_knocks_so_every_hold_rearranges_the_two_outputs_has_a_way_back_turns_both_over_in_two_and_keeps_a_table_exactly_where_it_treats_them_alike

set_option autoImplicit false

namespace APFPaper5.K2.UnderRecord122

open APFPaper5.K2.RunOfKnocks APFPaper5.K2.AHoldIsARunOfKnocks

/-- **The knock is a hold, under record 122. It comes back in four, and three knocks undo one.** -/
theorem under_record_122_the_knock_is_a_hold_it_comes_back_in_four_and_three_knocks_undo_it :
    IsRunOfKnocks knock ∧ knock^[4] = id ∧ ∀ x, knock^[3] (knock x) = x := by
  refine ⟨⟨1, rfl⟩, the_knock_four_times_is_no_step, fun x => ?_⟩
  rw [← Function.iterate_succ_apply, the_knock_four_times_is_no_step]; rfl

end APFPaper5.K2.UnderRecord122

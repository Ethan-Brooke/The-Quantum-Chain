/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFPaper5_K2_under_record_122_in_the_scope_of_16_November_19_24_the_knock_is_a_hold_that_turns_nothing_drawn_it_comes_back_in_four_and_three_knocks_undo_it
title: Under record 122, in the scope of 16 November 19:24, the knock is a hold that turns nothing drawn; it comes
 back in four, and three knocks undo it
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 11:11 Pacific: "yes and yes", the first yes to this
 seat's step 2: type 19:24's restriction into the Lean of the K2 end, so that the count follows the types and not a
 definition's note. Record 122, part 2 (basement since 2026-12-08.1): a hold is the occupant's own step of
 re-entry, typed as a run of knocks (row 454). 16 November 19:24: its scope, steps of re-entry that turn nothing
 drawn; the scope is named in the note of row 454's definition file and is in no type there. The basement's own
 sentence (installed 2026-11-28.1): a kept record is a mark that stays drawn, read here one way only, as row 459's
 statement 5 reads it. Imported: the K2 end under record 122 (its three parts, unchanged); row 459 (record 124
 typed; its statement 5, which uses only that one way).
status: PROVED, on the one named hypothesis.
statement: in words. For any reading of "keeps a record" under which a kept record is a mark that stays drawn: the
 knock is a hold (a run of knocks); it comes back in four; three knocks undo one; and it turns nothing drawn: on a
 ring at rest, knocked on, neither output keeps a record.
note: What it changes. 19:24's scope is now in the end's type, as its fourth part, and is met by the knock; the
 count can follow the types. The part the K2 end said before is unchanged. The fourth part is said of the ring's
 own knocked outputs, marks 3 and 7; that the knock on a place's two outputs is that step of the ring is row 416's,
 not re-proved here. WHAT IT DOES NOT SHOW. Record 124's second way (a mark that stays drawn is a kept record): not
 used. That 19:24 follows from anything: it is the end's meaning of "hold", now typed. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_K2_under_record_122_the_knock_is_a_hold_the_occupants_own_step_of_re_entry_it_comes_back_in_four_and_three_knocks_undo_it
import Theorems.Thm_APFPaper5_K2_under_record_124_an_output_at_rest_keeps_a_record_exactly_when_it_is_drawn_and_knocked_on_keeps_none_so_call_16s_clause_on_records_follows_each_way_of_the_ruling_needed

set_option autoImplicit false

namespace APFPaper5.K2.UnderRecord122InScope

open LawsOfForm APFPaper5.K2.RunOfKnocks APFPaper5.K2.KeptRecord

/-- **The K2 end in 19:24's scope.** For any reading of "keeps a record" under which a kept record stays drawn, the
knock is a hold, comes back in four, three knocks undo one, and it turns nothing drawn: on a ring at rest, knocked
on, neither output keeps a record. -/
theorem under_record_122_in_the_scope_of_19_24_the_knock_is_a_hold_that_turns_nothing_drawn
    (kept : (Nat → Bool) → Prop) (hkept : ∀ f : Nat → Bool, kept f → StaysDrawn f) :
    IsRunOfKnocks knock ∧ knock^[4] = id ∧ (∀ x, knock^[3] (knock x) = x) ∧
      ∀ hold : Nat, 4 ≤ hold → ∀ s : Fin 8 → Bool, eightStep false s = s →
        ¬ kept (fun t => sampledTrace eightStep hold s (2 * t) 3) ∧
          ¬ kept (fun t => sampledTrace eightStep hold s (2 * t) 7) := by
  obtain ⟨h1, h2, h3⟩ := APFPaper5.K2.UnderRecord122.under_record_122_the_knock_is_a_hold_it_comes_back_in_four_and_three_knocks_undo_it
  exact ⟨h1, h2, h3, fun hold hh s hs =>
    APFPaper5.K2.UnderRecord124.if_a_kept_record_stays_drawn_then_knocked_on_neither_output_keeps_one kept hkept hold hh s hs⟩

end APFPaper5.K2.UnderRecord122InScope

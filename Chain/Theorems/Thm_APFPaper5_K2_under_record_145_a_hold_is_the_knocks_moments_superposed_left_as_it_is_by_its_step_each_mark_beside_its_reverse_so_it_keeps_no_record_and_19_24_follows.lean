/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFPaper5_K2_under_record_145_a_hold_is_the_knocks_moments_superposed_left_as_it_is_by_its_step_each_mark_beside_its_reverse_so_it_keeps_no_record_and_19_24_follows
title: Under record 145, a hold is the knock's moments superposed: it is left as it is by its step, each of its marks
 stands beside its reverse, it reads nothing, and so it keeps no record (16 November 19:24 follows); the K2 end under
 record 145
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Record 145 (the author to this seat, 2026-12-09 16:31 Pacific: "yes"), read as in the
 definition node. 16 November 19:24: "A hold keeps no record", scope: steps of re-entry that turn nothing drawn
 (record 122, section 4). The basement's side-by-side sentence, typed in row 517 (ReadsOnlyOrientedMultiplicity: a
 reading reads a drawing only through its oriented multiplicity; like marks add, and a mark beside its reverse leaves
 nothing). The basement's sentence, read one way (record 124): a kept record is a mark that stays drawn, so nothing
 drawn keeps none. Imported: row 532's source on the ring at rest (record 124, statement 5), for the end's last part.
status: PROVED, on the named hypotheses of each statement.
statement: in words. On a place's two outputs, with the knock as the occupant's own step of re-entry.
 1. The knock comes back in four, and three knocks undo one.
 2. The knock's moments superposed are left as they are by the knock; the clock's two moments superposed are left as
    they are by rest (the knock twice).
 3. Every mark of a hold stands beside its reverse: its oriented multiplicity is nought at every way.
 4. A hold reads nothing: its number is nought.
 5. The clock's two moments drawn opposed are turned over by rest, and read twice the way's number: they tick.
 6. (16 November 19:24, derived.) For any reading of "keeps a record" that reads a drawing only through its oriented
    multiplicity and keeps no record of nothing drawn, a hold keeps no record.
 7. (The K2 end under record 145.) The knock comes back in four and three knocks undo one; the knock's moments
    superposed are a hold, left as they are by the knock; every hold keeps no record; and on a ring at rest, knocked
    on, neither output keeps a record (row 532's fourth part).
note: What it changes. Under record 145, "a hold keeps no record" is no longer a ruling the K2 end needs: it is 6,
 from the basement's side-by-side sentence and record 124 read one way. The end of 7 does not use the definition of
 a hold as a run of knocks (row 454), whose meaning was 19:24's; it uses record 145's. The scope of 19:24 (steps that
 turn nothing drawn) is met: a hold draws nothing (3). The physics, as this seat reads it (not claimed here): a hold
 is the stationary mode of the clock, dark to the way's reading; it records no when and makes no record; whether a
 state of it could give a record, and with what odds, is not said here, and Born stays barred. WHAT IT DOES NOT
 SHOW. That every step of re-entry of every occupant has moments of this kind: it is said on a place's two outputs,
 as row 532 was. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K2_UnderRecord145AHoldIsTheKnocksMomentsSuperposedOnAPlacesTwoOutputsTheClocksTwoMomentsTheirCarryAndNumber
import Theorems.Thm_APFPaper5_K2_under_record_124_an_output_at_rest_keeps_a_record_exactly_when_it_is_drawn_and_knocked_on_keeps_none_so_call_16s_clause_on_records_follows_each_way_of_the_ruling_needed

set_option autoImplicit false

namespace APFPaper5.K2.Record145

open APFPaper5.K2.RunOfKnocks APFOriented LawsOfForm APFPaper5.K2.KeptRecord

/-- **1. The knock comes back in four, and three knocks undo one.** -/
theorem the_knock_comes_back_in_four_and_three_undo_one :
    knock^[4] = id ∧ ∀ x, knock^[3] (knock x) = x := by
  refine ⟨?_, ?_⟩
  · funext x; rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl
  · rintro ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- **2. A hold is left as it is by its step.** -/
theorem a_hold_is_left_as_it_is_by_its_step (x : Bool × Bool) :
    carry knock (moments x) = moments x ∧ carry (fun y => knock (knock y)) (restMoments x) = restMoments x := by
  rcases x with ⟨a, b⟩
  refine ⟨?_, ?_⟩ <;> funext y <;> rcases y with ⟨c, d⟩ <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [carry, moments, restMoments, once, knock, Fintype.sum_prod_type]

/-- **3. Every mark of a hold stands beside its reverse.** -/
theorem every_mark_of_a_hold_stands_beside_its_reverse (c : Drawing (Bool × Bool)) (h : IsHold c) (w : Bool × Bool) :
    omult rev c w = 0 := by
  obtain ⟨x, rfl | rfl⟩ := h <;> rcases x with ⟨a, b⟩ <;> rcases w with ⟨c, d⟩ <;>
    cases a <;> cases b <;> cases c <;> cases d <;> simp [omult, rev, moments, restMoments, once, knock]

/-- **4. A hold reads nothing.** -/
theorem a_hold_reads_nothing (c : Drawing (Bool × Bool)) (h : IsHold c) : numOf c = 0 := by
  obtain ⟨x, rfl | rfl⟩ := h <;> rcases x with ⟨a, b⟩ <;> cases a <;> cases b <;>
    simp [numOf, moments, restMoments, once, knock, Fintype.sum_prod_type, APFMark.Inside.signZ] <;> ext <;> simp

/-- **5. The clock's two moments drawn opposed are turned over by rest, and read twice the way's number.** -/
theorem the_opposed_moments_tick (x : Bool × Bool) :
    carry (fun y => knock (knock y)) (opposedRest x) = -opposedRest x ∧
      numOf (opposedRest x) = 2 * ⟨APFMark.Inside.signZ x.1, APFMark.Inside.signZ x.2⟩ := by
  rcases x with ⟨a, b⟩
  refine ⟨?_, ?_⟩
  · funext y; rcases y with ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [carry, opposedRest, once, knock, Fintype.sum_prod_type]
  · cases a <;> cases b <;>
      simp [numOf, opposedRest, once, knock, Fintype.sum_prod_type, APFMark.Inside.signZ] <;> ext <;> simp

/-- **6. 16 November 19:24, derived: a hold keeps no record.** -/
theorem a_hold_keeps_no_record (kept : Drawing (Bool × Bool) → Prop)
    (hread : ReadsOnlyOrientedMultiplicity rev kept) (hnone : ¬ kept 0)
    (c : Drawing (Bool × Bool)) (h : IsHold c) : ¬ kept c := by
  have e : omult rev c = omult rev 0 := by
    funext w
    rw [every_mark_of_a_hold_stands_beside_its_reverse c h w]
    simp [omult]
  rw [hread c 0 e]
  exact hnone

/-- **7. The K2 end under record 145.** -/
theorem the_k2_end_under_record_145
    (keptTrace : (Nat → Bool) → Prop) (hkept : ∀ f : Nat → Bool, keptTrace f → StaysDrawn f)
    (kept : Drawing (Bool × Bool) → Prop) (hread : ReadsOnlyOrientedMultiplicity rev kept) (hnone : ¬ kept 0) :
    knock^[4] = id ∧ (∀ x, knock^[3] (knock x) = x) ∧
      (∀ x, IsHold (moments x) ∧ carry knock (moments x) = moments x) ∧
      (∀ c, IsHold c → ¬ kept c) ∧
      ∀ hold : Nat, 4 ≤ hold → ∀ s : Fin 8 → Bool, eightStep false s = s →
        ¬ keptTrace (fun t => sampledTrace eightStep hold s (2 * t) 3) ∧
          ¬ keptTrace (fun t => sampledTrace eightStep hold s (2 * t) 7) := by
  obtain ⟨h4, h3⟩ := the_knock_comes_back_in_four_and_three_undo_one
  exact ⟨h4, h3, fun x => ⟨⟨x, Or.inl rfl⟩, (a_hold_is_left_as_it_is_by_its_step x).1⟩,
    fun c h => a_hold_keeps_no_record kept hread hnone c h,
    fun hold hh s hs =>
      APFPaper5.K2.UnderRecord124.if_a_kept_record_stays_drawn_then_knocked_on_neither_output_keeps_one
        keptTrace hkept hold hh s hs⟩

end APFPaper5.K2.Record145

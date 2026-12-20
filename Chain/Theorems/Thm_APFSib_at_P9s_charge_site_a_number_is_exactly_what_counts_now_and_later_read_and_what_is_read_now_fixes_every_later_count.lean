/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_at_P9s_charge_site_a_number_is_exactly_what_counts_now_and_later_read_and_what_is_read_now_fixes_every_later_count
title: At P9's charge site, a number is exactly what counts now and later read, and what is read now fixes every
 later count
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 11:53 ("msg first then yes"). The author's rulings of 2026-11-20 14:04 and
 14:11 HST, typed abstractly in passes 115 and 116 as hexactL and hnow (Theorems
 Thm_APFPaper6_a_number_is_what_counts_now_and_later_can_read_and_every_step_carries_by_the_number_alone and
 Thm_APFPaper6_what_is_read_now_fixes_the_number_and_checks_against_gauge_and_quantum_structure). P9 (19 November
 13:31), charged on the trial's supplied relay and tick field (diff version 6).
status: theorems on supplied definitions. Research under record 196; no count change.
statement: in words. Fields are the trial's V3 → Num4; a count is what two fields count together at a place on a
 heading, beyond what each counts alone; a stretch is a list of the trial's ticks.
 1. (countAt_true, countAt_false) On a heading, two fields count together twice the sum of the products of their
    two parts there.
 2. (the_four_parts_are_read_now_against_four_unit_fields) Read now against a unit field at the place, each of a
    field's four parts there comes out, twice.
 3. (the_same_counts_now_give_the_same_field) Fields that count the same now with every field, at every place and
    on each heading, are one field.
 4. (one_field_gives_the_same_counts_now_and_later) One field gives the same counts at every place, on each heading,
    after every stretch.
 5. (a_number_is_exactly_what_counts_now_and_later_read_at_the_charge_site) THE RULING OF 14:04 as pass 115 types it
    (hexactL), said of the trial's own fields, ticks and counts: two fields are one exactly when, after every
    stretch, they count the same with every field.
 6. (what_is_read_now_fixes_every_later_count_at_the_charge_site) THE RULING OF 14:11 as pass 116 types it (hnow),
    said of the same: fields that count the same now count the same after every stretch.
 7. (one_field_exactly_when_the_same_counts_now_at_the_charge_site) pass 116's sentence in full, said of the same.
 8. (a_tick_of_the_trial_runs_keeps_no_record_and_carries_the_field) the stretches are the trial's own record-free
    steps: a tick always runs, keeps no record, leaves the book, and carries the field by tickField.
note: What it shows. At the site where P9 is charged, what a way holds is a Num4 field by type, the ticks act on the
 field alone, and the counts at a place read both headings. There both rulings are theorems: 3 (separation) is
 arithmetic of the counts, and 4 (descent) is immediate because the field is all there is to carry. So the two
 records can be marked as consequences of P9 at its charge site, with the count's definition and the supplied tick.
 What it does not show. That the rulings follow without P9: descent (4) is where P9 is used, by type, and without it
 it is row 353's gap (record 106). Pass 115's control world, where a number holds what no count reads now, still
 stands as the world without P9's reading. That the count is the world's: it is this seat's typing of the 19
 November 09:43 reading (ways counted one and two at a time), per heading, as pass 115 notes ways meet only at one
 place with one heading. The relay and tick law are supplied model choices (Auditor 198; MSG builder 485). Makings
 are not stretches: 14:04 was read as not covering them. Nothing here is said of two things that are tied (the
 14:11 record's scope). The count: none. Neither ruling is counted in BASIS 64; P9 stays.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_CountsWhereWaysMeetOnTheTrialFieldOnEachHeadingAndTheTicksAsStretchesOfCarryingOn

set_option autoImplicit false

namespace APFSib.TwentyNovember

open APFPaper6.TurnRule3 APFPaper6.MarkGrid

/-- On the heading with the axis, two fields count together twice the sum of the products of their parts there. -/
theorem countAt_true (p : V3) (ψ e : V3 → Num4) :
    countAt p true ψ e = 2 * ((ψ p).r * (e p).r + (ψ p).x * (e p).x) := by
  simp only [countAt, wOn, addN]
  ring

/-- On the heading against the axis, the same with the other two parts. -/
theorem countAt_false (p : V3) (ψ e : V3 → Num4) :
    countAt p false ψ e = 2 * ((ψ p).y * (e p).y + (ψ p).z * (e p).z) := by
  simp only [countAt, wOn, addN]
  ring

/-- Read now against a unit field at the place, each of a field's four parts there comes out, twice. -/
theorem the_four_parts_are_read_now_against_four_unit_fields (p : V3) (ψ : V3 → Num4) :
    countAt p true ψ (onlyAt p ⟨1, 0, 0, 0⟩) = 2 * (ψ p).r ∧
      countAt p true ψ (onlyAt p ⟨0, 1, 0, 0⟩) = 2 * (ψ p).x ∧
      countAt p false ψ (onlyAt p ⟨0, 0, 1, 0⟩) = 2 * (ψ p).y ∧
      countAt p false ψ (onlyAt p ⟨0, 0, 0, 1⟩) = 2 * (ψ p).z := by
  simp [countAt_true, countAt_false, onlyAt]

/-- Fields that count the same now with every field, at every place and on each heading, are one field. -/
theorem the_same_counts_now_give_the_same_field (ψ φ : V3 → Num4)
    (h : ∀ (p : V3) (hd : Bool) (e : V3 → Num4), countAt p hd ψ e = countAt p hd φ e) : ψ = φ := by
  funext p
  obtain ⟨a1, a2, a3, a4⟩ := the_four_parts_are_read_now_against_four_unit_fields p ψ
  obtain ⟨b1, b2, b3, b4⟩ := the_four_parts_are_read_now_against_four_unit_fields p φ
  have c1 := h p true (onlyAt p ⟨1, 0, 0, 0⟩)
  have c2 := h p true (onlyAt p ⟨0, 1, 0, 0⟩)
  have c3 := h p false (onlyAt p ⟨0, 0, 1, 0⟩)
  have c4 := h p false (onlyAt p ⟨0, 0, 0, 1⟩)
  apply Num4.ext <;> linarith

/-- One field gives the same counts at every place, on each heading, after every stretch. -/
theorem one_field_gives_the_same_counts_now_and_later (ψ φ : V3 → Num4) (h : ψ = φ) :
    ∀ (t : List (Fin 3)) (p : V3) (hd : Bool) (e : V3 → Num4),
      countAt p hd (ticks t ψ) e = countAt p hd (ticks t φ) e := by
  subst h
  intro t p hd e
  rfl

/-- The ruling of 14:04, as pass 115 types it (hexactL), said of the trial's own fields, ticks and counts. -/
theorem a_number_is_exactly_what_counts_now_and_later_read_at_the_charge_site (ψ φ : V3 → Num4) :
    ψ = φ ↔ ∀ (t : List (Fin 3)) (p : V3) (hd : Bool) (e : V3 → Num4),
      countAt p hd (ticks t ψ) e = countAt p hd (ticks t φ) e := by
  constructor
  · exact one_field_gives_the_same_counts_now_and_later ψ φ
  · intro h
    exact the_same_counts_now_give_the_same_field ψ φ (fun p hd e => h [] p hd e)

/-- The ruling of 14:11, as pass 116 types it (hnow), said of the same: fields that count the same now count the
same after every stretch. -/
theorem what_is_read_now_fixes_every_later_count_at_the_charge_site (ψ φ : V3 → Num4)
    (h : ∀ (p : V3) (hd : Bool) (e : V3 → Num4), countAt p hd ψ e = countAt p hd φ e) :
    ∀ (t : List (Fin 3)) (p : V3) (hd : Bool) (e : V3 → Num4),
      countAt p hd (ticks t ψ) e = countAt p hd (ticks t φ) e :=
  one_field_gives_the_same_counts_now_and_later ψ φ (the_same_counts_now_give_the_same_field ψ φ h)

/-- Pass 116's sentence in full, said of the same: one field exactly when the same counts now. -/
theorem one_field_exactly_when_the_same_counts_now_at_the_charge_site (ψ φ : V3 → Num4) :
    ψ = φ ↔ ∀ (p : V3) (hd : Bool) (e : V3 → Num4), countAt p hd ψ e = countAt p hd φ e := by
  constructor
  · intro h p hd e
    rw [h]
  · exact the_same_counts_now_give_the_same_field ψ φ

/-- The stretches are the trial's own record-free steps: a tick always runs, keeps no record, leaves the book as it
is, and carries the field by tickField. -/
theorem a_tick_of_the_trial_runs_keeps_no_record_and_carries_the_field (k : Fin 3) (s : St) :
    runs (Fr.tick k) s ∧ kf (Fr.tick k) = ∅ ∧ act (Fr.tick k) s = (s.1, tickField (k + 1) s.2) := by
  refine ⟨?_, rfl, rfl⟩
  exact trivial

end APFSib.TwentyNovember

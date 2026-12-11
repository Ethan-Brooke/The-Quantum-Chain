/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_lead_L8_on_families_at_a_point_Qs_added_words_say_exactly_that_a_making_reads_a_family_only_through_its_number_and_the_pole_with_nothing_else_held_has_no_family_at_it
title: Lead L8. On the builder's families at a point, Q's added words say exactly that a making reads a family
 only through its number; and the second pole with nothing else held has no family at it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 08:14 Pacific: "Proceed with L8". A direction; not a
 ruling. Lead L8 of BASIS version 2 (the builder, 2026-12-04 19:34): "Q's added words against row 375,
 statement 7", owner Sib, "Open; turns on call 9". Q is the builder's named hypothesis of row 351: at the pole
 where only the second component is held, side a cannot be gained "whatever else is held"; the last four
 words are added to the ruling of 2026-11-19 05:56 HST, which row 351 uses as worded only at the two poles.
 Row 375, statement 7 (the builder): a family's tally has as many ways on each heading as the family has
 members. Call 9 (the builder's tee-up of the ten calls, held by record 109): do contexts of one modulator
 belong to the family at a point? ON FILE AND USED AS LEMMAS: the builder's rows 374 and 375; this seat's rows
 383 and 384 (2026-12-04 17:56 and 18:13: under L and the pole a making reads a family only through its
 tally's number on the first heading; no family that is not empty holds ways on one heading only); this
 seat's lemmas on the number of a tally. ON FILE AND SET BESIDE THIS: row 383, statement 2, the control for
 call 9 answered yes; row 382, statement 9, and the builder's control of pass 360, on K3's carrier.
status: PROVED, of SUPPLIED data: the builder's family of contexts of two modulators at a point, and a making
 typed as in rows 383 and 384, by what it leaves from one context, added over a family's members. That
 adding is L said of a family's members; it is in the typing and is not derived. Nothing is derived from the
 six inputs.
statement: in words. "The pole of rows 383 and 384" is their hypothesis: from a first-heading way with one
 second-heading way, and its reverse with another that is not the first one's reverse, the making leaves
 nothing in sum.
 1. A family whose tally's number has nothing on the first heading holds each first-heading way as often as
    its reverse.
 2. Such a family has twice as many members as it holds of two of the four first-heading ways: an even number.
 3. No family that is not empty holds no way on the first heading.
 4. So the second pole with nothing else held asks nothing of a making on families: no family is there.
 5. Leaving nothing at every family at the second pole (number nought on the first heading, not nought on the
    second) is exactly the pole of rows 383 and 384.
 6. And that pole is exactly: two families whose tallies' numbers agree on the first heading leave the same.
 7. Control. A making that counts the members adds over them, and a family of two members has the number of
    the empty family, yet the two leave different amounts.
note: What it shows, for lead L8. Said of families, Q's added words are neither more nor less than what they
 were brought in to give: that a making reads a family only through its number (statements 5 and 6). Row
 375, statement 7, does not derive them. It shows that the pole as the ruling words it, with nothing else
 held, has no family at it (statements 1 to 4), so that the ruling as worded is silent on families and every
 making meets it there (statement 7 is one that reads more than the number). So under call 9 answered no,
 the added words are the whole of what the second pole says of a family. Under yes the pole as worded has
 families at it and the added words are still needed (row 383, statement 2). Either way they stay a premise
 of the makings route. WHAT IT DOES NOT SHOW. That the added words hold. That 05:56 is to be read of a
 family's number. Anything of row 351's own setting, K3's carrier with a third part: that a family's third
 part is its tally beyond its number is by reading. The makings route is not under the six end theorems
 (BASIS version 2). No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_making_that_adds_over_the_builders_family_at_a_point_and_leaves_nothing_at_the_second_pole_reads_the_family_only_through_the_number_of_its_tally_on_the_first_heading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.QsAddedWordsOnAFamily

open LawsOfForm APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays APFOne.FamilyAtAPoint APFSib.TallyThm
  APFSib.AMakingReadsTheBuildersFamilyByItsNumber

/-- **1. A family whose tally's number has nothing on the first heading holds each first-heading way as often
as its reverse.** -/
theorem a_family_with_nothing_on_the_first_heading_in_its_number_holds_each_first_way_as_often_as_its_reverse
    (fam : Family) (hr : (numT (tallyOf fam)).r = 0) (hx : (numT (tallyOf fam)).x = 0) :
    ∀ v : UWay, v.1 = true → tallyOf fam (oppU v) = tallyOf fam v := by
  rw [numT_r] at hr
  rw [numT_x] at hx
  rintro ⟨h, a, b⟩ hv
  simp only at hv
  subst hv
  cases a <;> cases b <;> simp only [oppU, Bool.not_true, Bool.not_false] <;> omega

/-- **2. Such a family has twice as many members as it holds of two of the four first-heading ways.** The first
part of the number being nought is enough for this. -/
theorem so_such_a_family_holds_its_first_ways_in_pairs_and_has_an_even_number_of_members
    (fam : Family) (hr : (numT (tallyOf fam)).r = 0) :
    (fam.length : ℤ) = 2 * (tallyOf fam (true, false, false) + tallyOf fam (true, false, true)) := by
  have h7 := (a_familys_tally_has_as_many_ways_on_each_heading_as_the_family_has_members fam).1
  rw [numT_r] at hr
  simp only [countOn, sum_uway] at h7
  simp at h7
  omega

/-- **3. No family that is not empty holds no way on the first heading.** -/
theorem no_family_that_is_not_empty_holds_no_way_on_the_first_heading (fam : Family) (h : fam ≠ []) :
    ¬ ∀ v : UWay, v.1 = true → tallyOf fam v = 0 := by
  intro hall
  have h7 := (a_familys_tally_has_as_many_ways_on_each_heading_as_the_family_has_members fam).1
  have hl : 0 < fam.length := List.length_pos_iff.2 h
  have a1 := hall (true, false, false) rfl
  have a2 := hall (true, false, true) rfl
  have a3 := hall (true, true, false) rfl
  have a4 := hall (true, true, true) rfl
  simp only [countOn, sum_uway] at h7
  simp [a1, a2, a3, a4] at h7
  omega

/-- **4. So the second pole with nothing else held asks nothing of a making on families.** Whatever a making
leaves from one context, the condition is met: no family is there. -/
theorem so_the_second_pole_with_nothing_else_held_asks_nothing_of_a_making_on_families
    (mu : UWay → UWay → ℝ) (fam : Family) (h : fam ≠ [])
    (hnone : ∀ v : UWay, v.1 = true → tallyOf fam v = 0) :
    (fam.map (fun c => mu (true, (readsCell c.1).2 3, (readsCell c.1).2 7)
        (false, (readsCell c.2).2 3, (readsCell c.2).2 7))).sum = 0 :=
  absurd hnone (no_family_that_is_not_empty_holds_no_way_on_the_first_heading fam h)

/-- A state of the modulator can be had reading any two outputs. Used below. -/
theorem every_two_outputs_are_read_from_some_state_of_the_modulator :
    ∃ s : Bool → Bool → St modulator,
      ∀ a b : Bool, (readsCell (s a b)).2 3 = a ∧ (readsCell (s a b)).2 7 = b := by
  refine ⟨fun a b => ((fun _ => Form.blank,
      fun j => if j.val = 4 then (if a then marked else Form.blank)
        else if j.val = 8 then (if b then marked else Form.blank) else Form.blank) : St modulator), ?_⟩
  intro a b
  cases a <;> cases b <;> exact ⟨rfl, rfl⟩

/-- **5. Leaving nothing at every family at the second pole is exactly the pole of rows 383 and 384.** -/
theorem leaving_nothing_at_every_family_at_the_second_pole_is_exactly_the_pole_of_rows_383_and_384
    (mu : UWay → UWay → ℝ) :
    (∀ fam : Family, (numT (tallyOf fam)).r = 0 → (numT (tallyOf fam)).x = 0 →
        ((numT (tallyOf fam)).y ≠ 0 ∨ (numT (tallyOf fam)).z ≠ 0) →
        (fam.map (fun c => mu (true, (readsCell c.1).2 3, (readsCell c.1).2 7)
          (false, (readsCell c.2).2 3, (readsCell c.2).2 7))).sum = 0) ↔
      ∀ w v v' : UWay, w.1 = true → v.1 = false → v'.1 = false → v' ≠ oppU v →
        mu w v + mu (oppU w) v' = 0 := by
  obtain ⟨s, hs⟩ := every_two_outputs_are_read_from_some_state_of_the_modulator
  have hs3 : ∀ a b : Bool, (readsCell (s a b)).2 3 = a := fun a b => (hs a b).1
  have hs7 : ∀ a b : Bool, (readsCell (s a b)).2 7 = b := fun a b => (hs a b).2
  constructor
  · rintro P ⟨hw0, a, b⟩ ⟨hv0, c, d⟩ ⟨hv0', c', d'⟩ hw hv hv' hne
    simp only at hw hv hv'
    subst hw
    subst hv
    subst hv'
    have e := a_familys_tally_has_as_its_number_the_sum_of_its_members_numbers
      [(s a b, s c d), (s (!a) (!b), s c' d')]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, numOfTwo, hs3, hs7] at e
    obtain ⟨er, ex, ey, ez⟩ := e
    have key := P [(s a b, s c d), (s (!a) (!b), s c' d')]
      (by rw [er]; cases a <;> simp [signZ])
      (by rw [ex]; cases b <;> simp [signZ])
      (by
        rw [ey, ez]
        revert hne
        cases c <;> cases d <;> cases c' <;> cases d' <;> simp [oppU, signZ])
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hs3, hs7, add_zero] at key
    exact key
  · intro hp fam hr hx _
    exact
      so_a_family_whose_tallys_number_has_nothing_on_the_first_heading_leaves_nothing_however_many_ways_it_holds_there
        mu hp fam hr hx

/-- **6. And that pole is exactly: two families whose tallies' numbers agree on the first heading leave the
same.** -/
theorem the_pole_of_rows_383_and_384_is_exactly_that_a_making_reads_a_family_only_through_its_number
    (mu : UWay → UWay → ℝ) :
    (∀ w v v' : UWay, w.1 = true → v.1 = false → v'.1 = false → v' ≠ oppU v →
        mu w v + mu (oppU w) v' = 0) ↔
      ∀ fam fam' : Family, (numT (tallyOf fam)).r = (numT (tallyOf fam')).r →
        (numT (tallyOf fam)).x = (numT (tallyOf fam')).x →
        (fam.map (fun c => mu (true, (readsCell c.1).2 3, (readsCell c.1).2 7)
            (false, (readsCell c.2).2 3, (readsCell c.2).2 7))).sum =
          (fam'.map (fun c => mu (true, (readsCell c.1).2 3, (readsCell c.1).2 7)
            (false, (readsCell c.2).2 3, (readsCell c.2).2 7))).sum := by
  constructor
  · intro hp fam fam' hr hx
    exact
      a_making_that_adds_over_a_family_at_a_point_and_leaves_nothing_at_the_second_pole_reads_it_only_through_its_tallys_number_on_the_first_heading
        mu hp fam fam' hr hx
  · intro hread
    refine (leaving_nothing_at_every_family_at_the_second_pole_is_exactly_the_pole_of_rows_383_and_384 mu).1 ?_
    intro fam hr hx _
    have e0 := a_familys_tally_has_as_its_number_the_sum_of_its_members_numbers ([] : Family)
    have h := hread fam [] (by rw [hr, e0.1]; simp) (by rw [hx, e0.2.1]; simp)
    simpa using h

/-- **7. Control. A making that counts the members adds over them; a family of two members has the number of
the empty family; yet the two leave different amounts.** By statement 4 it meets the second pole with nothing
else held. -/
theorem control_a_making_that_counts_the_members_reads_more_than_the_number_of_a_family :
    ∃ fam : Family,
      numT (tallyOf fam) = numT (tallyOf ([] : Family)) ∧
        (fam.map (fun _ => (1 : ℝ))).sum ≠ (([] : Family).map (fun _ => (1 : ℝ))).sum := by
  obtain ⟨s, hs⟩ := every_two_outputs_are_read_from_some_state_of_the_modulator
  have hs3 : ∀ a b : Bool, (readsCell (s a b)).2 3 = a := fun a b => (hs a b).1
  have hs7 : ∀ a b : Bool, (readsCell (s a b)).2 7 = b := fun a b => (hs a b).2
  refine ⟨[(s false false, s false false), (s true true, s true true)], ?_, by norm_num⟩
  have e := a_familys_tally_has_as_its_number_the_sum_of_its_members_numbers
    [(s false false, s false false), (s true true, s true true)]
  have e0 := a_familys_tally_has_as_its_number_the_sum_of_its_members_numbers ([] : Family)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, numOfTwo, hs3, hs7] at e e0
  obtain ⟨er, ex, ey, ez⟩ := e
  obtain ⟨fr, fx, fy, fz⟩ := e0
  ext
  · rw [er, fr]; simp [signZ]
  · rw [ex, fx]; simp [signZ]
  · rw [ey, fy]; simp [signZ]
  · rw [ez, fz]; simp [signZ]

end APFSib.QsAddedWordsOnAFamily

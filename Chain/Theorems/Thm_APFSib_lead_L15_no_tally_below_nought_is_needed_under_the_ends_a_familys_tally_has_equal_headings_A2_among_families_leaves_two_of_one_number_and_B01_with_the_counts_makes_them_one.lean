/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_lead_L15_no_tally_below_nought_is_needed_under_the_ends_a_familys_tally_has_equal_headings_A2_among_families_leaves_two_of_one_number_and_B01_with_the_counts_makes_them_one
title: Lead L15. No tally below nought is needed under the ends; a family's tally has none and has equal
 headings; A2 read among families leaves two tallies of one number; and B01 with the counts makes families
 of one number one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 08:36 Pacific: "Index first then proceed". A
 direction; not a ruling. Lead L15 of this seat's half of the basis (2026-12-04): "A tally may count below
 nought, and a family's tally never does. Row 369 uses minus the tally of a way to state record 104. That
 is a device of the typing. Its ground would be call 3. Check that nothing under the ends needs a count
 below nought beyond that one use." Call 3 (record 109, yes): "A held way with its sign turned counts as
 minus that way." Call 6 (record 109, yes; record 111): every record of the family at a point is a count of
 its ways one and two at a time. Call 7 (record 109, yes): B01, read for records. Call 9 (the builder's
 tee-up of the ten calls; held by record 109): "Do contexts of one modulator belong to the family at a
 point?", with "Nothing needs it yet". Call 12 (record 110, yes): a count at a place reads each way through
 K1's table on its two outputs, each output as a sign. The author to the builder, 2026-12-04 12:52, of the
 tally: "yes, it is what a2 uses to decide what is kept...". ON FILE AND USED AS LEMMAS: the builder's rows
 354, 366, 367, 369, 375 and the row that sets the kept score beside the kept table; this seat's lemmas on
 the number and the score of a tally (2026-12-01) and its helper of row 402. ON FILE AND SET BESIDE THIS:
 row 375, statement 7 (the limit); row 389 (a family reversed).
status: PROVED, of SUPPLIED data: this seat's tallies of unit ways and the builder's family of contexts of two
 modulators at a point. Statements 10 and 11 take B01 and the counts as named hypotheses, as row 375 does.
 Nothing is derived from the six inputs.
statement: in words. "The score" of two tallies by a table is the table summed over their pairs of ways.
 1. The tally of one way has no entry below nought.
 2. The common knock keeps the score of every two tallies with no entry below nought exactly when it keeps
    the score of every two tallies.
 3. Record 104 said with the sign on the count, against tallies with no entry below nought, is record 104
    as row 369 types it, with minus the tally of a way.
 4. Two tallies do one job against every tally with no entry below nought exactly when they do one job
    against every tally.
 5. So the end of row 369 holds with no tally below nought anywhere in it.
 6. A family's tally has no entry below nought.
 7. A tally is some family's tally exactly when it has no entry below nought and as many ways on one heading
    as on the other.
 8. So the tally of one way alone is no family's tally.
 9. With the overlap as the table, there are two families of two members each: their tallies have one
    number and differ; no count against any tally tells them apart; each is of least count among the
    families that do its job; and the first does not meet row 369's A2 premise as typed, because a tally no
    family holds does its job with fewer ways.
 10. Where every record of a family is a count one and two ways at a time by a table the knock keeps and the
    reverse turns over, two families whose tallies have one number are one object, by B01.
 11. In particular where every such count is by a whole multiple of the overlap.
note: What it shows, for lead L15. Under the ends a tally below nought enters in three places and not one:
 the kept score is asked of all tallies, record 104 is asked with minus a tally and against all tallies,
 and A2's job is compared against all tallies. None is needed (statements 2 to 5): each says the same of
 tallies with no entry below nought, record 104 with its sign on the count as call 3 words it. What a
 family's tally lacks beyond that is unequal headings (statements 6 to 8). Row 369's A2 premise compares a
 tally with tallies of unequal headings, which no family holds while call 9 is held; read among families
 it does not single out one tally of a number (statement 9). Statements 10 and 11 reach "families of one
 number are one" from B01 and the counts with no A2. WHAT IT DOES NOT SHOW. That A2 is to be read among
 families. That call 9 is yes or no. That every record's table meets the two conditions of statement 10:
 that is by calls 6 and 12 as read, and is a hypothesis here. That a realized tally is one tally: statement
 10 makes the objects one, not the tallies. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFPaper5_K3_record_104_set_at_the_half_turn_two_quarter_turns_of_a_held_way_count_as_the_way_with_its_sign_turned_just_when_the_reverse_turns_every_reading_over_and_four_count_nothing
import Theorems.Thm_APFPaper5_K3_the_score_is_kept_by_the_knock_exactly_when_the_table_is_so_premise_hS_is_the_ruling_on_holds_and_on_two_outputs_a_hold_must_carry_the_sign_of_what_it_turns_over
import Theorems.Thm_APFSib_lead_L8_on_families_at_a_point_Qs_added_words_say_exactly_that_a_making_reads_a_family_only_through_its_number_and_the_pole_with_nothing_else_held_has_no_family_at_it
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TalliesBelowNought

open LawsOfForm APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays APFOne.FamilyAtAPoint APFSib.TallyThm
  APFPaper5.K3.CountsReadOnlyTheNumber APFPaper5.K3.TheThreeReadings APFPaper5.K3.TheKnockKeepsTheScore
  APFPaper5.K3.HalfTurnIsSignTurned APFSib.QsAddedWordsOnAFamily

/-- **1. The tally of one way has no entry below nought.** -/
theorem the_tally_of_one_way_has_no_entry_below_nought (w v : UWay) : 0 ≤ single w v := by
  unfold single
  split_ifs <;> norm_num

/-- **2. The common knock keeps the score of every two tallies with no entry below nought exactly when it
keeps the score of every two tallies.** -/
theorem the_common_knock_keeps_the_score_of_tallies_with_no_entry_below_nought_exactly_when_it_keeps_every_score
    (P : UWay → UWay → ℤ) :
    (∀ n m : Tally, (∀ w, 0 ≤ n w) → (∀ w, 0 ≤ m w) →
      ∑ v, ∑ v', knockT n v * P v v' * knockT m v' = ∑ v, ∑ v', n v * P v v' * m v') ↔
    (∀ n m : Tally,
      ∑ v, ∑ v', knockT n v * P v v' * knockT m v' = ∑ v, ∑ v', n v * P v v' * m v') := by
  constructor
  · intro h
    have hk : ∀ w w', P (knockU w) (knockU w') = P w w' := by
      intro w w'
      have e := h (single w) (single w') (the_tally_of_one_way_has_no_entry_below_nought w)
        (the_tally_of_one_way_has_no_entry_below_nought w')
      rw [knocking_a_tally_of_one_way_gives_the_tally_of_the_knocked_way,
        knocking_a_tally_of_one_way_gives_the_tally_of_the_knocked_way,
        a_score_summed_over_two_tallies_of_one_way_each_is_the_table,
        a_score_summed_over_two_tallies_of_one_way_each_is_the_table] at e
      exact e
    exact fun n m => where_the_knock_keeps_the_table_it_keeps_the_score P hk n m
  · intro h n m _ _
    exact h n m

/-- **3. Record 104 with the sign on the count, against tallies with no entry below nought, is record 104 as
row 369 types it.** -/
theorem record_104_with_the_sign_on_the_count_against_tallies_with_no_entry_below_nought_is_record_104_as_typed
    (P : UWay → UWay → ℤ) :
    (∀ (w : UWay) (m : Tally), (∀ v, 0 ≤ m v) →
      ∑ v, ∑ v', single (knockU (knockU w)) v * P v v' * m v' =
        -∑ v, ∑ v', single w v * P v v' * m v') ↔
    (∀ (w : UWay) (m : Tally),
      ∑ v, ∑ v', single (knockU (knockU w)) v * P v v' * m v' =
        ∑ v, ∑ v', (fun u => -single w u) v * P v v' * m v') := by
  constructor
  · intro h
    refine (record_104_at_the_half_turn_holds_exactly_when_the_reverse_turns_every_reading_over P).2 ?_
    intro w v
    have e := h w (single v) (the_tally_of_one_way_has_no_entry_below_nought v)
    rw [the_knock_done_twice_is_the_reverse,
      a_score_summed_over_two_tallies_of_one_way_each_is_the_table,
      a_score_summed_over_two_tallies_of_one_way_each_is_the_table] at e
    exact e
  · intro h w m _
    rw [h w m]
    simp only [neg_mul, Finset.sum_neg_distrib]

/-- **4. Two tallies do one job against every tally with no entry below nought exactly when they do one job
against every tally.** -/
theorem two_tallies_do_one_job_against_tallies_with_no_entry_below_nought_exactly_when_against_every_tally
    (P : UWay → UWay → ℤ) (k n : Tally) :
    (∀ m : Tally, (∀ w, 0 ≤ m w) →
      ∑ w, ∑ w', k w * P w w' * m w' = ∑ w, ∑ w', n w * P w w' * m w') ↔
    (fun m : Tally => ∑ w, ∑ w', k w * P w w' * m w') =
      (fun m : Tally => ∑ w, ∑ w', n w * P w w' * m w') := by
  constructor
  · intro h
    have col : ∀ v, ∑ w, k w * P w v = ∑ w, n w * P w v := by
      intro v
      have e := h (single v) (the_tally_of_one_way_has_no_entry_below_nought v)
      simpa [single] using e
    funext m
    have L : ∀ t : Tally, ∑ w, ∑ w', t w * P w w' * m w' = ∑ v, (∑ w, t w * P w v) * m v := by
      intro t
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul]
    show ∑ w, ∑ w', k w * P w w' * m w' = ∑ w, ∑ w', n w * P w w' * m w'
    rw [L k, L n]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [col v]
  · intro h m _
    exact congrFun h m

/-- **5. So the end of row 369 holds with no tally below nought anywhere in it.** -/
theorem so_the_end_of_row_369_holds_with_no_tally_below_nought_anywhere_in_it
    (P : UWay → UWay → ℤ)
    (hS : ∀ n m : Tally, (∀ w, 0 ≤ n w) → (∀ w, 0 ≤ m w) →
      ∑ v, ∑ v', knockT n v * P v v' * knockT m v' = ∑ v, ∑ v', n v * P v v' * m v')
    (h104 : ∀ (w : UWay) (m : Tally), (∀ v, 0 ≤ m v) →
      ∑ v, ∑ v', single (knockU (knockU w)) v * P v v' * m v' =
        -∑ v, ∑ v', single w v * P v v' * m v')
    (n n' : Tally) (hn : ∀ w, 0 ≤ n w) (hn' : ∀ w, 0 ≤ n' w)
    (hA2 : ∀ k : Tally, (∀ w, 0 ≤ k w) →
      (∀ m : Tally, (∀ w, 0 ≤ m w) →
        ∑ w, ∑ w', k w * P w w' * m w' = ∑ w, ∑ w', n w * P w w' * m w') →
      ∑ w, n w ≤ ∑ w, k w)
    (hA2' : ∀ k : Tally, (∀ w, 0 ≤ k w) →
      (∀ m : Tally, (∀ w, 0 ≤ m w) →
        ∑ w, ∑ w', k w * P w w' * m w' = ∑ w, ∑ w', n' w * P w w' * m w') →
      ∑ w, n' w ≤ ∑ w, k w)
    (h : numT n = numT n') : n = n' :=
  so_with_the_common_knock_keeping_the_score_a_realized_tally_is_its_number P
    ((the_common_knock_keeps_the_score_of_tallies_with_no_entry_below_nought_exactly_when_it_keeps_every_score
      P).1 hS)
    ((record_104_with_the_sign_on_the_count_against_tallies_with_no_entry_below_nought_is_record_104_as_typed
      P).1 h104)
    n n' hn hn'
    (fun k hk hj => hA2 k hk
      ((two_tallies_do_one_job_against_tallies_with_no_entry_below_nought_exactly_when_against_every_tally
        P k n).2 hj))
    (fun k hk hj => hA2' k hk
      ((two_tallies_do_one_job_against_tallies_with_no_entry_below_nought_exactly_when_against_every_tally
        P k n').2 hj))
    h

/-- **6. A family's tally has no entry below nought.** -/
theorem a_familys_tally_has_no_entry_below_nought (fam : Family) (w : UWay) : 0 ≤ tallyOf fam w := by
  induction fam with
  | nil => simp [tallyOf]
  | cons c fam ih =>
    have e : tallyOf (c :: fam) = waysOf c + tallyOf fam := by simp [tallyOf]
    rw [e, Pi.add_apply]
    have h1 : 0 ≤ waysOf c w := by
      unfold waysOf
      exact add_nonneg (the_tally_of_one_way_has_no_entry_below_nought _ _)
        (the_tally_of_one_way_has_no_entry_below_nought _ _)
    linarith

/-- How many ways the tally of one way holds on a heading. -/
theorem the_tally_of_one_way_holds_one_way_on_its_own_heading_and_none_on_the_other (h : Bool) (w : UWay) :
    countOn h (single w) = if w.1 = h then 1 else 0 := by
  obtain ⟨a, b, c⟩ := w
  cases h <;> cases a <;> cases b <;> cases c <;> simp [countOn, sum_uway, single]

/-- A tally holds as many ways as it holds on the two headings together. -/
theorem a_tally_holds_as_many_ways_as_on_its_two_headings_together (t : Tally) :
    ∑ w, t w = countOn true t + countOn false t := by
  simp only [countOn, sum_uway]
  simp
  ring

/-- **7. A tally is some family's tally exactly when it has no entry below nought and as many ways on one
heading as on the other.** -/
theorem a_tally_is_some_familys_exactly_when_it_has_no_entry_below_nought_and_as_many_ways_on_each_heading
    (n : Tally) :
    (∃ fam : Family, tallyOf fam = n) ↔ ((∀ w, 0 ≤ n w) ∧ countOn true n = countOn false n) := by
  constructor
  · rintro ⟨fam, rfl⟩
    refine ⟨a_familys_tally_has_no_entry_below_nought fam, ?_⟩
    rw [(a_familys_tally_has_as_many_ways_on_each_heading_as_the_family_has_members fam).1,
      (a_familys_tally_has_as_many_ways_on_each_heading_as_the_family_has_members fam).2]
  · rintro ⟨hn, heq⟩
    have key : ∀ (N : ℕ) (t : Tally), (∀ w, 0 ≤ t w) → countOn true t = (N : ℤ) →
        countOn false t = (N : ℤ) → ∃ fam : Family, tallyOf fam = t := by
      intro N
      induction N with
      | zero =>
        intro t ht h1 h2
        have h1' : countOn true t = 0 := by simpa using h1
        have h2' : countOn false t = 0 := by simpa using h2
        have s1 : ∑ w : UWay, (if w.1 = true then t w else 0) = 0 := h1'
        have s2 : ∑ w : UWay, (if w.1 = false then t w else 0) = 0 := h2'
        have z1 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => by
          split_ifs
          · exact ht w
          · exact le_refl 0)).1 s1
        have z2 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => by
          split_ifs
          · exact ht w
          · exact le_refl 0)).1 s2
        refine ⟨[], ?_⟩
        funext w
        have a1 := z1 w (Finset.mem_univ w)
        have a2 := z2 w (Finset.mem_univ w)
        obtain ⟨a, b, c⟩ := w
        cases a
        · simpa [tallyOf] using a2.symm
        · simpa [tallyOf] using a1.symm
      | succ N ih =>
        intro t ht h1 h2
        have h1' : countOn true t = (N : ℤ) + 1 := by simpa using h1
        have h2' : countOn false t = (N : ℤ) + 1 := by simpa using h2
        have hN : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
        have exA : ∃ a : UWay, a.1 = true ∧ 1 ≤ t a := by
          by_contra hne
          have z : countOn true t = 0 := by
            unfold countOn
            refine Finset.sum_eq_zero fun w _ => ?_
            split_ifs with hw
            · have u1 : ¬ 1 ≤ t w := fun hh => hne ⟨w, hw, hh⟩
              have u2 := ht w
              omega
            · rfl
          omega
        have exB : ∃ b : UWay, b.1 = false ∧ 1 ≤ t b := by
          by_contra hne
          have z : countOn false t = 0 := by
            unfold countOn
            refine Finset.sum_eq_zero fun w _ => ?_
            split_ifs with hw
            · have u1 : ¬ 1 ≤ t w := fun hh => hne ⟨w, hw, hh⟩
              have u2 := ht w
              omega
            · rfl
          omega
        obtain ⟨⟨a1, a2, a3⟩, ha, hta⟩ := exA
        obtain ⟨⟨b1, b2, b3⟩, hb, htb⟩ := exB
        have ha' : a1 = true := ha
        have hb' : b1 = false := hb
        subst ha'
        subst hb'
        have sub : ∀ (h : Bool), countOn h (fun w => t w - single (true, a2, a3) w - single (false, b2, b3) w) =
            countOn h t - countOn h (single (true, a2, a3)) - countOn h (single (false, b2, b3)) := by
          intro h
          simp only [countOn, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          split_ifs <;> simp
        have hnon : ∀ w, 0 ≤ t w - single (true, a2, a3) w - single (false, b2, b3) w := by
          intro w
          by_cases e1 : w = (true, a2, a3)
          · subst e1
            simp [single]
            linarith
          · by_cases e2 : w = (false, b2, b3)
            · subst e2
              simp [single]
              linarith
            · simp [single, e1, e2]
              exact ht w
        have hc1 : countOn true (fun w => t w - single (true, a2, a3) w - single (false, b2, b3) w) =
            (N : ℤ) := by
          rw [sub, the_tally_of_one_way_holds_one_way_on_its_own_heading_and_none_on_the_other,
            the_tally_of_one_way_holds_one_way_on_its_own_heading_and_none_on_the_other, h1']
          simp
        have hc2 : countOn false (fun w => t w - single (true, a2, a3) w - single (false, b2, b3) w) =
            (N : ℤ) := by
          rw [sub, the_tally_of_one_way_holds_one_way_on_its_own_heading_and_none_on_the_other,
            the_tally_of_one_way_holds_one_way_on_its_own_heading_and_none_on_the_other, h2']
          simp
        obtain ⟨s, hs⟩ := every_two_outputs_are_read_from_some_state_of_the_modulator
        obtain ⟨fam', hf⟩ := ih _ hnon hc1 hc2
        refine ⟨(s a2 a3, s b2 b3) :: fam', ?_⟩
        have e : tallyOf ((s a2 a3, s b2 b3) :: fam') = waysOf (s a2 a3, s b2 b3) + tallyOf fam' := by
          simp [tallyOf]
        rw [e, hf]
        funext w
        show single (true, (readsCell (s a2 a3)).2 3, (readsCell (s a2 a3)).2 7) w +
            single (false, (readsCell (s b2 b3)).2 3, (readsCell (s b2 b3)).2 7) w +
            (t w - single (true, a2, a3) w - single (false, b2, b3) w) = t w
        rw [(hs a2 a3).1, (hs a2 a3).2, (hs b2 b3).1, (hs b2 b3).2]
        ring
    have hc : (0 : ℤ) ≤ countOn true n := by
      unfold countOn
      refine Finset.sum_nonneg fun w _ => ?_
      split_ifs
      · exact hn w
      · exact le_refl 0
    exact key (countOn true n).toNat n hn (Int.toNat_of_nonneg hc).symm
      (heq ▸ (Int.toNat_of_nonneg hc).symm)

/-- **8. So the tally of one way alone is no family's tally.** -/
theorem so_the_tally_of_one_way_alone_is_no_familys_tally (w : UWay) :
    ¬ ∃ fam : Family, tallyOf fam = single w := by
  intro h
  have e := ((a_tally_is_some_familys_exactly_when_it_has_no_entry_below_nought_and_as_many_ways_on_each_heading
    (single w)).1 h).2
  rw [the_tally_of_one_way_holds_one_way_on_its_own_heading_and_none_on_the_other,
    the_tally_of_one_way_holds_one_way_on_its_own_heading_and_none_on_the_other] at e
  obtain ⟨a, b, c⟩ := w
  cases a <;> simp at e

/-- The reverse turns every reading of the overlap over. -/
theorem the_reverse_turns_every_reading_of_the_overlap_over (w w' : UWay) :
    overlapU (oppU w) w' = -overlapU w w' :=
  where_the_common_knock_keeps_the_table_and_the_reverse_turns_its_reading_against_one_way_of_each_heading_over_the_reverse_turns_every_reading_over
    overlapU the_overlap_meets_both_conditions.1 the_overlap_meets_both_conditions.2 w w'

/-- A family's tally holds twice as many ways as the family has members. -/
theorem a_familys_tally_holds_twice_as_many_ways_as_the_family_has_members (g : Family) :
    ∑ w, tallyOf g w = 2 * (g.length : ℤ) := by
  rw [a_tally_holds_as_many_ways_as_on_its_two_headings_together,
    (a_familys_tally_has_as_many_ways_on_each_heading_as_the_family_has_members g).1,
    (a_familys_tally_has_as_many_ways_on_each_heading_as_the_family_has_members g).2]
  ring

/-- **9. With the overlap as the table: two families of two members each, of one number and different
tallies, that no count against any tally tells apart, each of least count among the families that do its job;
and the first does not meet row 369's A2 premise as typed.** -/
theorem among_families_two_of_least_count_for_their_job_have_one_number_and_different_tallies :
    ∃ fam fam' : Family,
      numT (tallyOf fam) = numT (tallyOf fam') ∧ tallyOf fam ≠ tallyOf fam' ∧
      (∀ m : Tally, ∑ w, ∑ w', tallyOf fam w * overlapU w w' * m w' =
        ∑ w, ∑ w', tallyOf fam' w * overlapU w w' * m w') ∧
      (∀ g : Family, (∀ c, scoreT (tallyOf g) (waysOf c) = scoreT (tallyOf fam) (waysOf c)) →
        ∑ w, tallyOf fam w ≤ ∑ w, tallyOf g w) ∧
      (∀ g : Family, (∀ c, scoreT (tallyOf g) (waysOf c) = scoreT (tallyOf fam') (waysOf c)) →
        ∑ w, tallyOf fam' w ≤ ∑ w, tallyOf g w) ∧
      ¬ (∀ k : Tally, (∀ w, 0 ≤ k w) →
        (fun m : Tally => ∑ w, ∑ w', k w * overlapU w w' * m w') =
          (fun m : Tally => ∑ w, ∑ w', tallyOf fam w * overlapU w w' * m w') →
        ∑ w, tallyOf fam w ≤ ∑ w, k w) := by
  obtain ⟨s, hs⟩ := every_two_outputs_are_read_from_some_state_of_the_modulator
  have h3 : ∀ a b, (readsCell (s a b)).2 3 = a := fun a b => (hs a b).1
  have h7 : ∀ a b, (readsCell (s a b)).2 7 = b := fun a b => (hs a b).2
  have W : ∀ a b a' b' : Bool, waysOf (s a b, s a' b') =
      fun v => single (true, a, b) v + single (false, a', b') v := by
    intro a b a' b'
    funext v
    show single (true, (readsCell (s a b)).2 3, (readsCell (s a b)).2 7) v +
        single (false, (readsCell (s a' b')).2 3, (readsCell (s a' b')).2 7) v = _
    rw [h3, h7, h3, h7]
  have T1 : tallyOf [(s false false, s false false), (s true true, s true false)] =
      fun v => single (true, false, false) v + single (false, false, false) v +
        (single (true, true, true) v + single (false, true, false) v) := by
    funext v
    simp [tallyOf, W]
  have T2 : tallyOf [(s true false, s false false), (s false true, s true false)] =
      fun v => single (true, true, false) v + single (false, false, false) v +
        (single (true, false, true) v + single (false, true, false) v) := by
    funext v
    simp [tallyOf, W]
  have N1 : numT (tallyOf [(s false false, s false false), (s true true, s true false)]) = ⟨0, 0, 0, 2⟩ := by
    rw [T1]
    ext <;> simp [numT_r, numT_x, numT_y, numT_z, single]
  have N2 : numT (tallyOf [(s true false, s false false), (s false true, s true false)]) = ⟨0, 0, 0, 2⟩ := by
    rw [T2]
    ext <;> simp [numT_r, numT_x, numT_y, numT_z, single]
  -- a family with that number has at least two members
  have two : ∀ g : Family, (∀ c, scoreT (tallyOf g) (waysOf c) =
      (0 : ℤ) * (numT (waysOf c)).r + 0 * (numT (waysOf c)).x + 0 * (numT (waysOf c)).y +
        2 * (numT (waysOf c)).z) → 2 ≤ (g.length : ℤ) := by
    intro g hg
    rcases g with _ | ⟨c1, _ | ⟨c2, g'⟩⟩
    · exfalso
      have e := hg (s false false, s false false)
      rw [the_score_of_two_tallies_is_the_product_of_their_numbers_part_by_part] at e
      rw [W] at e
      simp [tallyOf, numT_r, numT_x, numT_y, numT_z, single] at e
    · exfalso
      have e1 := hg (s false false, s false false)
      have e2 := hg (s false false, s true false)
      rw [the_score_of_two_tallies_is_the_product_of_their_numbers_part_by_part] at e1 e2
      have t1 : tallyOf [c1] = waysOf c1 := by simp [tallyOf]
      rw [t1, ← one_context_holds_the_tally_of_one_way_on_each_heading c1] at e1 e2
      rw [W] at e1 e2
      simp only [numOfTwo] at e1 e2
      generalize (readsCell c1.1).2 3 = o1 at e1 e2
      generalize (readsCell c1.1).2 7 = o2 at e1 e2
      generalize (readsCell c1.2).2 3 = o3 at e1 e2
      generalize (readsCell c1.2).2 7 = o4 at e1 e2
      simp [numT_r, numT_x, numT_y, numT_z, single] at e1 e2
      cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> simp [signZ] at e1 e2
    · simp only [List.length_cons]
      push_cast
      have := Int.natCast_nonneg g'.length
      linarith
  refine ⟨[(s false false, s false false), (s true true, s true false)],
    [(s true false, s false false), (s false true, s true false)], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [N1, N2]
  · intro h
    have e := congrFun h (true, false, false)
    rw [T1, T2] at e
    simp [single] at e
  · intro m
    exact a_table_the_reverse_turns_over_reads_a_tally_only_through_its_number overlapU
      the_reverse_turns_every_reading_of_the_overlap_over _ _ m (by rw [N1, N2])
  · intro g hg
    rw [a_familys_tally_holds_twice_as_many_ways_as_the_family_has_members,
      a_familys_tally_holds_twice_as_many_ways_as_the_family_has_members]
    have hl := two g (fun c => by
      rw [hg c, the_score_of_two_tallies_is_the_product_of_their_numbers_part_by_part, N1])
    simp only [List.length_cons, List.length_nil]
    push_cast
    linarith
  · intro g hg
    rw [a_familys_tally_holds_twice_as_many_ways_as_the_family_has_members,
      a_familys_tally_holds_twice_as_many_ways_as_the_family_has_members]
    have hl := two g (fun c => by
      rw [hg c, the_score_of_two_tallies_is_the_product_of_their_numbers_part_by_part, N2])
    simp only [List.length_cons, List.length_nil]
    push_cast
    linarith
  · intro hA2
    have hk := hA2 (fun v => single (false, false, false) v + single (false, true, false) v)
      (fun w => add_nonneg (the_tally_of_one_way_has_no_entry_below_nought _ _)
        (the_tally_of_one_way_has_no_entry_below_nought _ _))
      (by
        funext m
        refine a_table_the_reverse_turns_over_reads_a_tally_only_through_its_number overlapU
          the_reverse_turns_every_reading_of_the_overlap_over _ _ m ?_
        rw [N1]
        ext <;> simp [numT_r, numT_x, numT_y, numT_z, single])
    rw [a_familys_tally_holds_twice_as_many_ways_as_the_family_has_members] at hk
    simp [sum_uway, single] at hk

/-- **10. Where every record of a family is a count one and two ways at a time by a table the knock keeps and
the reverse turns over, two families whose tallies have one number are one object, by B01.** -/
theorem where_a_familys_records_are_counts_by_tables_the_knock_keeps_and_the_reverse_turns_over_by_B01_two_families_of_one_number_are_one
    {O ι : Type*} (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ w w', P (knockU w) (knockU w') = P w w') ∧ (∀ w w', P (oppU w) w' = -P w w') ∧
      ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam))
    (fam fam' : Family) (h : numT (tallyOf fam) = numT (tallyOf fam')) : obj fam = obj fam' := by
  apply hB01
  intro k
  obtain ⟨P, m, g, hk, hr, hg⟩ := hcounts k
  have hr2 : ∀ w w', P w (oppU w') = -P w w' := by
    intro w w'
    have e1 := hk (knockU (knockU (knockU w))) (knockU w')
    have e2 := hk (knockU (knockU w)) w'
    rw [the_knock_done_four_times_is_doing_nothing] at e1
    rw [← the_knock_done_twice_is_the_reverse w', e1, e2, the_knock_done_twice_is_the_reverse, hr]
  have first : ∀ t : Tally, ∑ w, ∑ w', tallyOf fam w * P w w' * t w' =
      ∑ w, ∑ w', tallyOf fam' w * P w w' * t w' := fun t =>
    a_table_the_reverse_turns_over_reads_a_tally_only_through_its_number P hr _ _ t h
  have second : ∀ t : Tally, ∑ w, ∑ w', t w * P w w' * tallyOf fam w' =
      ∑ w, ∑ w', t w * P w w' * tallyOf fam' w' := by
    intro t
    have e := a_table_the_reverse_turns_over_reads_a_tally_only_through_its_number (fun w w' => P w' w)
      (fun w w' => hr2 w' w) (tallyOf fam) (tallyOf fam') t h
    have sw : ∀ u : Tally, ∑ w, ∑ w', t w * P w w' * u w' = ∑ w, ∑ w', u w * P w' w * t w' := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
      ring
    rw [sw (tallyOf fam), sw (tallyOf fam')]
    exact e
  rw [hg, hg, (counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally P m fam).1,
    (counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally P m fam).2,
    (counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally P m fam').1,
    (counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally P m fam').2,
    first m, first (tallyOf fam), second (tallyOf fam')]

/-- **11. In particular where every such count is by a whole multiple of the overlap.** -/
theorem where_a_familys_records_are_counts_by_whole_multiples_of_the_overlap_by_B01_two_families_of_one_number_are_one
    {O ι : Type*} (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (c : ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      ∀ fam, ρ k (obj fam) = g (countOne (fun w w' => c * overlapU w w') m fam)
        (countTwo (fun w w' => c * overlapU w w') fam))
    (fam fam' : Family) (h : numT (tallyOf fam) = numT (tallyOf fam')) : obj fam = obj fam' := by
  refine where_a_familys_records_are_counts_by_tables_the_knock_keeps_and_the_reverse_turns_over_by_B01_two_families_of_one_number_are_one
    obj ρ hB01 (fun k => ?_) fam fam' h
  obtain ⟨c, m, g, hg⟩ := hcounts k
  refine ⟨fun w w' => c * overlapU w w', m, g, fun w w' => ?_, fun w w' => ?_, hg⟩
  · show c * overlapU (knockU w) (knockU w') = c * overlapU w w'
    rw [the_overlap_meets_both_conditions.1]
  · show c * overlapU (oppU w) w' = -(c * overlapU w w')
    rw [the_reverse_turns_every_reading_of_the_overlap_over]
    ring

end APFSib.TalliesBelowNought

/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper5_K1_on_Sibs_tallies_one_tally_of_each_number_holds_no_way_with_its_reverse_and_where_A2_realizes_the_cheapest_tally_that_does_a_job_it_holds_none_the_job_does_not_read
title: On Sib's tallies, one tally of each number holds no way with its reverse; and where A2 realizes the
 cheapest tally that does a job, it holds no way with its reverse that the job does not read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 12:52 Pacific: "yes, it is what a2 uses to decide
 what is kept...", to this seat's answer of 12:4x that, as written, A2 ranges over what a protocol keeps and
 not over tallies, and to its offer to type the cheapest-tally theorem with the price supplied. Read here,
 for this file only, as: A2 compares the tallies that do one job and realizes a cheapest one. That reading
 is not yet confirmed by the author, and FOUNDATION_INPUTS (B07a) is not consumed or edited. The price of a
 tally, its count of ways (epsilon each; epsilon drops out), is SUPPLIED; on file the bill prices records
 kept, and carrying is held, not booked. Imported: row 353 (APFPaper5.K1.SettledByTwoOutputs) and through it
 Sib's tally definitions and theorems.
status: PROVED, of Sib's SUPPLIED tallies, on the named hypotheses: a tally of ways holds each way nought or
 more times; A2 realizes a tally of least count among those that do its job; and, for items 5 and 6, the
 job goes through the number.
statement: in words. A tally of ways is one with no entry below nought.
 1. (every_tally_of_ways_strips_to_one_with_no_way_held_with_its_reverse) From each tally of ways, taking
    away each way together with its reverse as often as both are held leaves a tally of ways of the same
    number, no larger way by way, holding no way together with its reverse.
 2. (a_tally_of_ways_with_no_way_held_with_its_reverse_lies_under_every_tally_of_ways_of_its_number) Such a
    tally is no larger, way by way, than any tally of ways of its number; so it holds the fewest ways of its
    number, and two such tallies of one number are one.
 3. (taking_away_a_way_and_its_reverse_keeps_the_number, ..._takes_two_from_the_count,
    ..._leaves_a_tally_of_ways) Taking away a way and its reverse keeps the number, takes two from the count,
    and, from a tally that holds both, leaves a tally of ways.
 4. (where_A2_realizes_the_cheapest_tally_that_does_a_job_it_holds_no_way_with_its_reverse_that_the_job_does_not_read)
    If a tally of ways is of least count among the tallies of ways that do its job, then taking away any way
    it holds together with its reverse changes the job.
 5. (where_the_job_goes_through_the_number_a_realized_tally_holds_no_way_with_its_reverse,
    where_the_job_goes_through_the_number_two_realized_tallies_of_one_number_are_one,
    so_every_reading_of_a_realized_tally_goes_through_its_number) If tallies of one number do one job, a
    realized tally holds no way with its reverse; two realized tallies of one number are one; so every
    reading of a realized tally, the count and the agreement among them, goes through its number.
 6. (where_the_job_reads_the_count_two_realized_tallies_of_one_number_can_differ) A control: with a job that
    reads the number and the count, a way tallied with its reverse and the empty tally are both realized,
    have one number, and differ.
note: What it shows. On the reading above and the supplied price, A2 leaves no way tallied with its reverse
 that the job does not read. If the job goes through the number, the realized tally is fixed by its number,
 and nothing held lies beyond it. What it does not show: that the job goes through the number. The control
 shows A2 alone does not give it. So the gap stays where row 353 put it: does a making read a place's count
 of ways, or only its number? What A2 adds is that no unread cancelled pair is held: whatever lies beyond the
 number is read by the job. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_K1_a_settled_state_of_Spencer_Browns_modulator_is_fixed_by_its_two_outputs_and_on_Sibs_tallies_what_the_number_does_not_see_is_ways_tallied_with_their_reverses

set_option autoImplicit false

open APFPaper6.TurnRule3 APFSib.UnitWays APFSib.TallyThm APFPaper5.K1.SettledByTwoOutputs

namespace APFPaper5.K1.LeastCountTally

theorem crossing_both_outputs_twice_gives_the_way_back (w : UWay) : oppU (oppU w) = w := by
  obtain ⟨a, b, c⟩ := w
  simp [oppU]

theorem a_way_crossed_on_both_outputs_is_another_way (w : UWay) : oppU w ≠ w := by
  obtain ⟨a, b, c⟩ := w
  cases b <;> simp [oppU]

theorem the_tally_of_a_way_read_at_a_crossed_way (w v : UWay) :
    single w (oppU v) = single (oppU w) v := by
  unfold single
  by_cases h : v = oppU w
  · subst h
    simp [crossing_both_outputs_twice_gives_the_way_back]
  · have h' : oppU v ≠ w := fun e => h (by rw [← e, crossing_both_outputs_twice_gives_the_way_back])
    simp [h, h']

/-- **1. Stripping.** -/
theorem every_tally_of_ways_strips_to_one_with_no_way_held_with_its_reverse (n : Tally)
    (hn : ∀ w, 0 ≤ n w) :
    ∃ r : Tally, (∀ w, 0 ≤ r w) ∧ (∀ w, r w = 0 ∨ r (oppU w) = 0) ∧ numT r = numT n ∧
      ∀ w, r w ≤ n w := by
  refine ⟨fun w => n w - min (n w) (n (oppU w)), fun w => ?_, fun w => ?_, ?_, fun w => ?_⟩
  · have := min_le_left (n w) (n (oppU w))
    dsimp only
    linarith
  · dsimp only
    rw [crossing_both_outputs_twice_gives_the_way_back]
    rcases le_total (n w) (n (oppU w)) with h | h
    · left
      rw [min_eq_left h]
      ring
    · right
      rw [min_eq_left h]
      ring
  · rw [two_tallies_have_one_number_exactly_when_what_one_holds_more_it_holds_as_often_of_each_way_as_of_its_reverse]
    intro v
    rw [crossing_both_outputs_twice_gives_the_way_back, min_comm (n (oppU v)) (n v)]
    ring
  · have := le_min (hn w) (hn (oppU w))
    dsimp only
    linarith

/-- **2. Under every tally of its number.** -/
theorem a_tally_of_ways_with_no_way_held_with_its_reverse_lies_under_every_tally_of_ways_of_its_number
    (n m : Tally) (hfree : ∀ w, n w = 0 ∨ n (oppU w) = 0) (hm : ∀ w, 0 ≤ m w)
    (h : numT m = numT n) (w : UWay) : n w ≤ m w := by
  have hs := (two_tallies_have_one_number_exactly_when_what_one_holds_more_it_holds_as_often_of_each_way_as_of_its_reverse
    m n).1 h w
  have h1 := hm w
  have h2 := hm (oppU w)
  rcases hfree w with h0 | h0 <;> omega

/-- **2. So it holds the fewest ways of its number.** -/
theorem a_tally_of_ways_with_no_way_held_with_its_reverse_holds_the_fewest_ways_of_its_number
    (n m : Tally) (hfree : ∀ w, n w = 0 ∨ n (oppU w) = 0) (hm : ∀ w, 0 ≤ m w)
    (h : numT m = numT n) : ∑ w, n w ≤ ∑ w, m w :=
  Finset.sum_le_sum fun w _ =>
    a_tally_of_ways_with_no_way_held_with_its_reverse_lies_under_every_tally_of_ways_of_its_number
      n m hfree hm h w

/-- **2. And two such tallies of one number are one.** -/
theorem two_tallies_of_ways_of_one_number_with_no_way_held_with_its_reverse_are_one (n n' : Tally)
    (hn : ∀ w, 0 ≤ n w) (hn' : ∀ w, 0 ≤ n' w) (hf : ∀ w, n w = 0 ∨ n (oppU w) = 0)
    (hf' : ∀ w, n' w = 0 ∨ n' (oppU w) = 0) (h : numT n = numT n') : n = n' :=
  funext fun w => le_antisymm
    (a_tally_of_ways_with_no_way_held_with_its_reverse_lies_under_every_tally_of_ways_of_its_number
      n n' hf hn' h.symm w)
    (a_tally_of_ways_with_no_way_held_with_its_reverse_lies_under_every_tally_of_ways_of_its_number
      n' n hf' hn h w)

/-- **3. Taking away a way and its reverse keeps the number.** -/
theorem taking_away_a_way_and_its_reverse_keeps_the_number (n : Tally) (w : UWay) :
    numT (fun v => n v - single w v - single (oppU w) v) = numT n := by
  rw [two_tallies_have_one_number_exactly_when_what_one_holds_more_it_holds_as_often_of_each_way_as_of_its_reverse]
  intro v
  rw [the_tally_of_a_way_read_at_a_crossed_way, the_tally_of_a_way_read_at_a_crossed_way,
    crossing_both_outputs_twice_gives_the_way_back]
  ring

/-- **3. It takes two from the count.** -/
theorem taking_away_a_way_and_its_reverse_takes_two_from_the_count (n : Tally) (w : UWay) :
    ∑ v, (n v - single w v - single (oppU w) v) = ∑ v, n v - 2 := by
  have h1 : ∑ v, single w v = 1 := by simp [single]
  have h2 : ∑ v, single (oppU w) v = 1 := by simp [single]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2]
  ring

/-- **3. From a tally that holds both, it leaves a tally of ways.** -/
theorem taking_away_a_way_and_its_reverse_from_a_tally_that_holds_both_leaves_a_tally_of_ways
    (n : Tally) (hn : ∀ v, 0 ≤ n v) (w : UWay) (h1 : 1 ≤ n w) (h2 : 1 ≤ n (oppU w)) (v : UWay) :
    0 ≤ n v - single w v - single (oppU w) v := by
  have hne := a_way_crossed_on_both_outputs_is_another_way w
  unfold single
  by_cases ha : v = w
  · have hb : ¬ v = oppU w := fun e => hne (by rw [← e]; exact ha)
    rw [if_pos ha, if_neg hb]
    subst ha
    linarith
  · by_cases hb : v = oppU w
    · rw [if_neg ha, if_pos hb]
      subst hb
      linarith
    · rw [if_neg ha, if_neg hb]
      linarith [hn v]

/-- **4. Where A2 realizes the cheapest tally that does a job.** -/
theorem where_A2_realizes_the_cheapest_tally_that_does_a_job_it_holds_no_way_with_its_reverse_that_the_job_does_not_read
    {κ : Type} (job : Tally → κ) (n : Tally) (hn : ∀ w, 0 ≤ n w)
    (hA2 : ∀ m : Tally, (∀ w, 0 ≤ m w) → job m = job n → ∑ w, n w ≤ ∑ w, m w)
    (w : UWay) (h1 : 1 ≤ n w) (h2 : 1 ≤ n (oppU w)) :
    job (fun v => n v - single w v - single (oppU w) v) ≠ job n := by
  intro hj
  have hle : ∑ v, n v ≤ ∑ v, (n v - single w v - single (oppU w) v) :=
    hA2 _ (taking_away_a_way_and_its_reverse_from_a_tally_that_holds_both_leaves_a_tally_of_ways
      n hn w h1 h2) hj
  rw [taking_away_a_way_and_its_reverse_takes_two_from_the_count] at hle
  linarith

/-- **5. Where the job goes through the number, a realized tally holds no way with its reverse.** -/
theorem where_the_job_goes_through_the_number_a_realized_tally_holds_no_way_with_its_reverse
    {κ : Type} (job : Tally → κ) (hjob : ∀ m m' : Tally, numT m = numT m' → job m = job m')
    (n : Tally) (hn : ∀ w, 0 ≤ n w)
    (hA2 : ∀ m : Tally, (∀ w, 0 ≤ m w) → job m = job n → ∑ w, n w ≤ ∑ w, m w) (w : UWay) :
    n w = 0 ∨ n (oppU w) = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have g1 := hn w
  have g2 := hn (oppU w)
  exact where_A2_realizes_the_cheapest_tally_that_does_a_job_it_holds_no_way_with_its_reverse_that_the_job_does_not_read
    job n hn hA2 w (by omega) (by omega) (hjob _ _ (taking_away_a_way_and_its_reverse_keeps_the_number n w))

/-- **5. Two realized tallies of one number are one.** -/
theorem where_the_job_goes_through_the_number_two_realized_tallies_of_one_number_are_one
    {κ : Type} (job : Tally → κ) (hjob : ∀ m m' : Tally, numT m = numT m' → job m = job m')
    (n n' : Tally) (hn : ∀ w, 0 ≤ n w) (hn' : ∀ w, 0 ≤ n' w)
    (hA2 : ∀ m : Tally, (∀ w, 0 ≤ m w) → job m = job n → ∑ w, n w ≤ ∑ w, m w)
    (hA2' : ∀ m : Tally, (∀ w, 0 ≤ m w) → job m = job n' → ∑ w, n' w ≤ ∑ w, m w)
    (h : numT n = numT n') : n = n' :=
  two_tallies_of_ways_of_one_number_with_no_way_held_with_its_reverse_are_one n n' hn hn'
    (where_the_job_goes_through_the_number_a_realized_tally_holds_no_way_with_its_reverse job hjob n hn hA2)
    (where_the_job_goes_through_the_number_a_realized_tally_holds_no_way_with_its_reverse job hjob n' hn' hA2')
    h

/-- **5. So every reading of a realized tally goes through its number.** -/
theorem so_every_reading_of_a_realized_tally_goes_through_its_number
    {κ α : Type} (job : Tally → κ) (hjob : ∀ m m' : Tally, numT m = numT m' → job m = job m')
    (F : Tally → α) (n n' : Tally) (hn : ∀ w, 0 ≤ n w) (hn' : ∀ w, 0 ≤ n' w)
    (hA2 : ∀ m : Tally, (∀ w, 0 ≤ m w) → job m = job n → ∑ w, n w ≤ ∑ w, m w)
    (hA2' : ∀ m : Tally, (∀ w, 0 ≤ m w) → job m = job n' → ∑ w, n' w ≤ ∑ w, m w)
    (h : numT n = numT n') : F n = F n' := by
  rw [where_the_job_goes_through_the_number_two_realized_tallies_of_one_number_are_one job hjob n n' hn hn'
    hA2 hA2' h]

/-- **6. A control: where the job reads the count, two realized tallies of one number can differ.** -/
theorem where_the_job_reads_the_count_two_realized_tallies_of_one_number_can_differ (w : UWay) :
    let job : Tally → Num4 × ℤ := fun m => (numT m, ∑ v, m v)
    let p : Tally := fun v => single w v + single (oppU w) v
    let e : Tally := fun _ => 0
    (∀ v, 0 ≤ p v) ∧ (∀ v, 0 ≤ e v) ∧
      (∀ m : Tally, (∀ v, 0 ≤ m v) → job m = job p → ∑ v, p v ≤ ∑ v, m v) ∧
      (∀ m : Tally, (∀ v, 0 ≤ m v) → job m = job e → ∑ v, e v ≤ ∑ v, m v) ∧
      numT p = numT e ∧ p ≠ e := by
  intro job p e
  refine ⟨fun v => ?_, fun v => le_refl _, fun m _ hj => ?_, fun m _ hj => ?_, ?_, ?_⟩
  · show 0 ≤ single w v + single (oppU w) v
    unfold single
    split_ifs <;> norm_num
  · exact le_of_eq (congrArg Prod.snd hj).symm
  · exact le_of_eq (congrArg Prod.snd hj).symm
  · show numT (fun v => single w v + single (oppU w) v) = numT (fun _ => 0)
    rw [a_way_tallied_with_its_opposite_has_number_nought, the_number_of_the_empty_tally_is_nought]
  · exact a_way_tallied_with_its_reverse_is_not_the_empty_tally w

end APFPaper5.K1.LeastCountTally

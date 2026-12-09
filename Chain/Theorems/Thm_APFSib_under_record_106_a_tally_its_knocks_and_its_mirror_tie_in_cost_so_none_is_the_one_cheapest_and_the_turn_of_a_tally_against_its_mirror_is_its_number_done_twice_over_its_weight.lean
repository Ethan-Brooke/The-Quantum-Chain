/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_under_record_106_a_tally_its_knocks_and_its_mirror_tie_in_cost_so_none_is_the_one_cheapest_and_the_turn_of_a_tally_against_its_mirror_is_its_number_done_twice_over_its_weight
title: The author's question read as a tie in cost. Under record 106 a tally's number, its knocks and its mirror
 hold the same count of ways, so they tie in cost, and they have one weight. So among the numbers that do a job
 which the knock keeps, none but nought is the one cheapest, and among those that do a job which the mirror
 keeps, the one cheapest has no second part. The turn of a number against its mirror is the number done twice
 over its weight: it has size one. For two and one it is three and four over five, which never comes back.
 Control: a tie in cost is wider than these, since three and nought ties with two and one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-04 13:24 Pacific: "could the circle be related to the walk out and the
 walk back at a tie - both paths are walked?" and 13:38 Pacific: "read as cost tie". A question and a direction,
 NOT rulings. The builder's RULING RECORD, record 106 (13:21 Pacific): A2 compares the tallies of held ways that
 do one job and realizes a cheapest one; each held way uses epsilon of its context's capacity. The cost of a
 tally is read here as its count of ways, and on one heading the least count of a number with parts u and v
 as |u| + |v| (the builder's note on pass 361, by hand there). Input B07b's wording at revision 2026-11-28.1,
 read today from the installed file: "generically, configurations are separated by their total costs rather
 than identified". The argument of statements 2 and 3 is the spine's for B07b (unique_minimum_has_no_side),
 as this seat's note of 2026-12-02 on the tie rule in general records it; it is retyped here on numbers and
 neither file is imported. Imported: the builder's two-part product gmul (Def_APFPaper6_TurnRule) and his
 theorem of 2026-11-20 that the three-four turn never comes back, the turn being the pull-back seat's of
 2026-11-16. On file and not imported: this seat's file of 2026-12-03 (the mirror takes a number to a knock
 of itself exactly on the eight lines).
status: PROVED on their hypotheses. Numbers are pairs of whole numbers on one heading. No form of an input is
 declared, assumed or consumed, and no world of the six is built here. NOT typed: that a job is kept by the
 knock or by the mirror; that a making reads the turn of one tied tally against another; that such turns fill
 the circle across a family of contexts; that a tie in cost is what the author's "both paths are walked"
 means beyond this reading.
statement: in words. The knock of a number (u, v) is (-v, u). Its mirror is (u, -v). (1) The knock and the
 mirror keep the count of ways and the weight. (2) Among the numbers that do a job which the knock keeps, no
 number but nought is cheaper than every other. (3) Among the numbers that do a job which the mirror keeps, a
 number that is cheaper than every other has no second part. (4) A number done twice, times its mirror, is the
 number times its weight; and the number done twice has for its size the weight times itself. (5) Two and one
 and its mirror each hold three ways; two and one done twice is three and four; three and four times the mirror
 is five times two and one. (6) That turn, repeated, never comes back. (7) Control. Three and nought and two
 and one hold three ways each, with weights nine and five.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper6_a_step_with_number_three_four_never_comes_back_and_keeps_every_share

open APFPaper6.TurnRule

namespace APFSib.CostTieUnderRecord106

/-- (1) The knock and the mirror keep the count of ways and the weight. -/
theorem the_knock_and_the_mirror_keep_the_count_of_ways_and_the_weight (u v : ℤ) :
    (-v).natAbs + u.natAbs = u.natAbs + v.natAbs ∧ u.natAbs + (-v).natAbs = u.natAbs + v.natAbs ∧
      (-v) * (-v) + u * u = u * u + v * v ∧ u * u + (-v) * (-v) = u * u + v * v := by
  refine ⟨by omega, by omega, by ring, by ring⟩

/-- (2) Among the numbers that do a job which the knock keeps, no number but nought is cheaper than every
other. -/
theorem among_the_numbers_that_do_a_job_the_knock_keeps_no_number_but_nought_is_the_one_cheapest
    (job : ℤ × ℤ → Prop) (hjob : ∀ z : ℤ × ℤ, job z → job (-z.2, z.1))
    (z : ℤ × ℤ) (hz : job z)
    (hmin : ∀ w : ℤ × ℤ, job w → w ≠ z → z.1.natAbs + z.2.natAbs < w.1.natAbs + w.2.natAbs) :
    z = (0, 0) := by
  obtain ⟨u, v⟩ := z
  by_contra hne
  have hk : ((-v, u) : ℤ × ℤ) ≠ (u, v) := by
    intro h
    have h1 : -v = u := congrArg Prod.fst h
    have h2 : u = v := congrArg Prod.snd h
    apply hne
    have hu : u = 0 := by omega
    have hv : v = 0 := by omega
    rw [hu, hv]
  have h : u.natAbs + v.natAbs < (-v).natAbs + u.natAbs := hmin (-v, u) (hjob (u, v) hz) hk
  omega

/-- (3) Among the numbers that do a job which the mirror keeps, a number that is cheaper than every other has
no second part. -/
theorem among_the_numbers_that_do_a_job_the_mirror_keeps_the_one_cheapest_has_no_second_part
    (job : ℤ × ℤ → Prop) (hjob : ∀ z : ℤ × ℤ, job z → job (z.1, -z.2))
    (z : ℤ × ℤ) (hz : job z)
    (hmin : ∀ w : ℤ × ℤ, job w → w ≠ z → z.1.natAbs + z.2.natAbs < w.1.natAbs + w.2.natAbs) :
    z.2 = 0 := by
  obtain ⟨u, v⟩ := z
  show v = 0
  by_contra hne
  have hk : ((u, -v) : ℤ × ℤ) ≠ (u, v) := by
    intro h
    have h2 : -v = v := congrArg Prod.snd h
    omega
  have h : u.natAbs + v.natAbs < u.natAbs + (-v).natAbs := hmin (u, -v) (hjob (u, v) hz) hk
  omega

/-- (4) A number done twice, times its mirror, is the number times its weight; and the number done twice has
for its size the weight times itself. So the number done twice over its weight is a turn of size one that
carries the mirror onto the number. -/
theorem a_number_done_twice_carries_its_mirror_onto_the_number_times_its_weight_and_has_the_weight_for_its_size
    (u v : ℤ) :
    gmul (gmul (u, v) (u, v)) (u, -v) = ((u * u + v * v) * u, (u * u + v * v) * v) ∧
      (gmul (u, v) (u, v)).1 * (gmul (u, v) (u, v)).1 + (gmul (u, v) (u, v)).2 * (gmul (u, v) (u, v)).2 =
        (u * u + v * v) * (u * u + v * v) := by
  simp only [gmul, Prod.mk.injEq]
  refine ⟨⟨by ring, by ring⟩, by ring⟩

/-- (5) Two and one and its mirror each hold three ways; two and one done twice is three and four; three and
four times the mirror is five times two and one. -/
theorem two_and_one_and_its_mirror_hold_three_ways_each_and_the_turn_of_one_against_the_other_is_three_and_four_over_five :
    (2 : ℤ).natAbs + (1 : ℤ).natAbs = 3 ∧ (2 : ℤ).natAbs + (-1 : ℤ).natAbs = 3 ∧
      gmul (2, 1) (2, 1) = (3, 4) ∧ gmul (3, 4) (2, -1) = (5 * 2, 5 * 1) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- (6) The turn of two and one against its mirror, repeated, never comes back. -/
theorem the_turn_of_two_and_one_against_its_mirror_repeated_never_comes_back (n : ℕ) :
    (Nat.iterate (gmul (gmul (2, 1) (2, 1))) n (gmul (2, 1) (2, 1))).1 ≠ 0 ∧
      (Nat.iterate (gmul (gmul (2, 1) (2, 1))) n (gmul (2, 1) (2, 1))).2 ≠ 0 := by
  have h : gmul (2, 1) (2, 1) = (3, 4) := by decide
  rw [h]
  exact the_three_four_turn_repeated_never_comes_back n

/-- (7) Control. A tie in cost is wider than a number, its knocks and its mirrors: three and nought and two and
one hold three ways each, and their weights are nine and five. -/
theorem control_three_and_nought_ties_in_cost_with_two_and_one_and_their_weights_are_nine_and_five :
    (3 : ℤ).natAbs + (0 : ℤ).natAbs = (2 : ℤ).natAbs + (1 : ℤ).natAbs ∧
      (3 : ℤ) * 3 + 0 * 0 = 9 ∧ (2 : ℤ) * 2 + 1 * 1 = 5 := by
  refine ⟨by decide, by decide, by decide⟩

end APFSib.CostTieUnderRecord106

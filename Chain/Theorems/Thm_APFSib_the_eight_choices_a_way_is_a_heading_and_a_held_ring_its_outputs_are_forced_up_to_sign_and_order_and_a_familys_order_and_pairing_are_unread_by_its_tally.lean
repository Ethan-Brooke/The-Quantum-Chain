/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_the_eight_choices_a_way_is_a_heading_and_a_held_ring_its_outputs_are_forced_up_to_sign_and_order_and_a_familys_order_and_pairing_are_unread_by_its_tally
title: The eight choices. A unit way is a heading and a held ring; the ring's two outputs are forced up to sign
 and order; a family's order and the pairing of its rings are unread by its tally; and which tallies a place
 holds
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 13:56 Pacific: "proceed", to this seat's Next
 line of 13:22: "the eight choices that are mine. I will say of each what forces it or which ruling it is".
 A direction; not a ruling. The builder's BASIS version 10 (13:08), section 3, and his NOTE of pass 402,
 section 2: "What remains is Sib's eight. The open questions she is on: whether `Tally`, `UWay` and `single`
 are forced by 09:43 and calls 1 and 8; whether `numU`'s headings follow from the grid's split; whether
 `Family` and `waysOf` reduce to record 107 and the labelling." Call 1 (record 109): a place's own
 distinctions are its two outputs. Call 8 (record 109): the context of marks at a point is two modulators.
 Record 107: a place is the family of contexts at a point. Record 115, call 19: held is settled. ON FILE AND
 USED AS LEMMAS: the builder's rows 353, 414 and 415 (statements 5 and 9); this seat's rows 405 (statement
 7 and two lemmas), 407 (statement 1) and 418 (statement 5). ON FILE AND SET BESIDE THIS: the builder's row
 375, which says of the family on the world of marks that its order is unread; this seat's file of
 2026-12-03 on a number at a place as two arms, which has the turn in place acting on each arm.
status: PROVED, of SUPPLIED data: the builder's family on Spencer-Brown's ring (row 414), K1's ring, and this
 seat's tallies of 2026-12-01. No definition is added. Nothing is derived from the six inputs.
statement: in words.
 1. A tally holds one way once and no other exactly when it is the tally of that one way.
 2. Each pair of outputs is held by exactly one held ring.
 3. The four listed rings are held.
 4. On the four listed rings, a pair of marks tells them apart exactly when one is mark 2 or 3 and the
    other is mark 6 or 7.
 5. A pair of marks tells the held rings apart exactly when one is mark 2 or 3 and the other is mark 6 or 7.
 6. On a held ring, mark 2 is mark 3 turned over, and mark 6 is mark 7 turned over.
 7. A family rearranged holds the same tally.
 8. A family's tally reads its first rings and its second rings, and not how they are paired.
 9. Two contexts with their second rings exchanged hold the same tally.
 10. So where a family's records are its counts, by B01 how the rings of a family are paired into contexts
    is no fact.
 11. Exchanging the two rings of every context exchanges the two headings of the tally.
 12. A tally is some family's on the ring exactly when it has no entry below nought and as many ways on each
    heading.
 13. The turn in place by the unit keeps each of the two arms, and carries the first part to the second.
note: What it shows. Of the eight choices BASIS version 10 leaves to this seat: `single` is fixed by what it
 says (statement 1). `UWay` is a heading and a held ring, since each pair of outputs is held by one held
 ring and no other (statement 2). In `waysOf`, that the outputs are marks 3 and 7 is forced up to sign and order: no other
 pair of marks tells the held rings apart, but for each mark's turned-over twin and the two taken in the
 other order (statements 5 and 6). `Family` as a list reads no order (statement 7), and `Ctx2` as a pair
 reads no pairing (statements 8 to 10); which ring is first is the labelling of the headings (statement
 11). `Tally` with whole entries is wider than what is held, which is exactly the tallies of statement 12.
 The split of `numU`'s headings is the turn's own (statement 13, with this seat's row 407). WHAT IT DOES
 NOT SHOW. That a context is two rings (call 8), that a place's distinctions are its outputs (call 1), that
 a place is a family (record 107). That a place may hold the same context more than once: that is what a
 count is, and is not ruled apart from 19 November 09:43. That an output reads as a sign: this seat's row
 407, on its named conditions H1 to H3; by the builder's row 408 the end at a place does not turn on it.
 Statement 10 takes B01 and the counts as named hypotheses, as the builder's row 415 does. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_on_Spencer_Browns_ring_a_familys_tally_and_counts_are_the_only_readings_that_add_over_members_and_which_numbers_a_family_and_a_field_of_families_of_held_rings_hold
import Theorems.Thm_APFSib_lead_L15_no_tally_below_nought_is_needed_under_the_ends_a_familys_tally_has_equal_headings_A2_among_families_leaves_two_of_one_number_and_B01_with_the_counts_makes_them_one
import Theorems.Thm_APFSib_leads_L12_and_L16_a_reading_of_a_way_that_turns_with_the_knock_reads_the_reverse_as_minus_with_each_part_on_one_output_it_is_the_signs_up_to_scale_and_which_value_is_one_is_unseen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFSib.TheEightChoices

open LawsOfForm APFPaper6.TurnRule3 APFSib.UnitWays APFOne.FamilyOnTheRing APFSib.TallyThm
open APFPaper5.K1.SideAndRing (held knock)

/-- **1. A tally holds one way once and no other exactly when it is the tally of that one way.** -/
theorem a_tally_holds_one_way_once_and_no_other_exactly_when_it_is_the_tally_of_that_one_way (w : UWay)
    (T : Tally) : (T w = 1 ∧ ∀ v, v ≠ w → T v = 0) ↔ T = single w := by
  constructor
  · rintro ⟨h1, h0⟩
    funext v
    by_cases hv : v = w
    · subst hv
      simp [single, h1]
    · simp [single, hv, h0 v hv]
  · rintro rfl
    exact ⟨by simp [single], fun v hv => by simp [single, hv]⟩

/-- **2. Each pair of outputs is held by exactly one held ring.** -/
theorem each_pair_of_outputs_is_held_by_exactly_one_held_ring (p q : Bool) :
    ∃! z : APFPaper5.K1.SideAndRing.St, held z ∧ z.2 3 = p ∧ z.2 7 = q := by
  obtain ⟨s, hs⟩ := APFSib.OnTheRing.every_pair_of_outputs_is_held_by_some_held_ring
  refine ⟨s p q, hs p q, ?_⟩
  rintro z ⟨hz, h3, h7⟩
  obtain ⟨h, e3, e7⟩ := hs p q
  obtain ⟨a1, a2⟩ :=
    APFPaper5.K1.SettledByTwoOutputs.a_settled_state_and_its_input_are_fixed_by_its_two_outputs _ _ _ _ hz h
      (h3.trans e3.symm) (h7.trans e7.symm)
  exact Prod.ext a1 a2

/-- **3. The four listed rings are held.** -/
theorem the_four_listed_rings_are_held (side : Fin 4 → Bool) (V : Fin 4 → Fin 8 → Bool)
    (hside : side = ![false, false, true, true])
    (hV : V = ![![false, false, true, false, true, false, false, true],
      ![true, false, false, true, false, false, true, false],
      ![false, false, true, false, false, true, true, false],
      ![false, true, false, true, false, false, false, true]]) (a : Fin 4) : held (side a, V a) := by
  subst hside
  subst hV
  fin_cases a <;> (show eightStep _ _ = _; funext k; fin_cases k <;> rfl)

/-- **4. On the four listed rings, a pair of marks tells them apart exactly when one is mark 2 or 3 and the
other is mark 6 or 7.** -/
theorem on_the_four_listed_rings_a_pair_of_marks_tells_them_apart_exactly_when_one_is_mark_2_or_3_and_the_other_mark_6_or_7
    (V : Fin 4 → Fin 8 → Bool)
    (hV : V = ![![false, false, true, false, true, false, false, true],
      ![true, false, false, true, false, false, true, false],
      ![false, false, true, false, false, true, true, false],
      ![false, true, false, true, false, false, false, true]]) :
    ∀ i j : Fin 8, (∀ a b : Fin 4, V a i = V b i → V a j = V b j → a = b) ↔
      (((i = 2 ∨ i = 3) ∧ (j = 6 ∨ j = 7)) ∨ ((i = 6 ∨ i = 7) ∧ (j = 2 ∨ j = 3))) := by
  subst hV
  decide

/-- **5. A pair of marks tells the held rings apart exactly when one is mark 2 or 3 and the other is mark 6
or 7.** -/
theorem a_pair_of_marks_tells_the_held_rings_apart_exactly_when_one_is_mark_2_or_3_and_the_other_mark_6_or_7
    (i j : Fin 8) :
    (∀ z z' : APFPaper5.K1.SideAndRing.St, held z → held z' → z.2 i = z'.2 i → z.2 j = z'.2 j → z = z') ↔
      (((i = 2 ∨ i = 3) ∧ (j = 6 ∨ j = 7)) ∨ ((i = 6 ∨ i = 7) ∧ (j = 2 ∨ j = 3))) := by
  obtain ⟨side, hside⟩ : ∃ side : Fin 4 → Bool, side = ![false, false, true, true] := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Fin 4 → Fin 8 → Bool, V = ![![false, false, true, false, true, false, false, true],
      ![true, false, false, true, false, false, true, false],
      ![false, false, true, false, false, true, true, false],
      ![false, true, false, true, false, false, false, true]] := ⟨_, rfl⟩
  have hheld := the_four_listed_rings_are_held side V hside hV
  have key := on_the_four_listed_rings_a_pair_of_marks_tells_them_apart_exactly_when_one_is_mark_2_or_3_and_the_other_mark_6_or_7
    V hV i j
  have hfour : ∀ z : APFPaper5.K1.SideAndRing.St, held z → ∃ a : Fin 4, z = (side a, V a) := by
    rintro ⟨a, s⟩ hz
    have hs : eightStep a s = s := hz
    subst hside
    subst hV
    rcases APFPaper5.K1.SettledByTwoOutputs.a_settled_state_is_one_of_four a s hs with
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  constructor
  · intro h
    refine key.1 fun a b e1 e2 => ?_
    have e := h _ _ (hheld a) (hheld b) e1 e2
    have e' : V a = V b := congrArg Prod.snd e
    have inj : ∀ a b : Fin 4, V a = V b → a = b := by
      subst hV
      decide
    exact inj a b e'
  · intro hd z z' hz hz' e1 e2
    obtain ⟨a, rfl⟩ := hfour z hz
    obtain ⟨b, rfl⟩ := hfour z' hz'
    have hab : a = b := key.2 hd a b e1 e2
    rw [hab]

/-- **6. On a held ring, mark 2 is mark 3 turned over, and mark 6 is mark 7 turned over.** -/
theorem on_a_held_ring_mark_2_is_mark_3_turned_over_and_mark_6_is_mark_7_turned_over
    (z : APFPaper5.K1.SideAndRing.St) (hz : held z) : z.2 2 = !(z.2 3) ∧ z.2 6 = !(z.2 7) := by
  obtain ⟨a, s⟩ := z
  have hs : eightStep a s = s := hz
  rcases APFPaper5.K1.SettledByTwoOutputs.a_settled_state_is_one_of_four a s hs with
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- **7. A family rearranged holds the same tally.** -/
theorem a_family_on_the_ring_rearranged_holds_the_same_tally (fam fam' : Family) (h : fam.Perm fam') :
    tallyOf fam = tallyOf fam' := by
  unfold tallyOf
  exact (h.map waysOf).sum_eq

/-- **8. A family's tally reads its first rings and its second rings, and not how they are paired.** -/
theorem a_familys_tally_reads_its_first_rings_and_its_second_rings_and_not_how_they_are_paired (fam : Family) :
    tallyOf fam = (fam.map fun c => single (true, c.1.2 3, c.1.2 7)).sum +
      (fam.map fun c => single (false, c.2.2 3, c.2.2 7)).sum := by
  induction fam with
  | nil => simp [tallyOf]
  | cons c fam ih =>
    have e : tallyOf (c :: fam) = waysOf c + tallyOf fam := by simp [tallyOf]
    have w : waysOf c = single (true, c.1.2 3, c.1.2 7) + single (false, c.2.2 3, c.2.2 7) := rfl
    rw [e, ih, w]
    funext v
    simp only [List.map_cons, List.sum_cons, Pi.add_apply]
    ring

/-- **9. Two contexts with their second rings exchanged hold the same tally.** -/
theorem two_contexts_with_their_second_rings_exchanged_hold_the_same_tally
    (a b c d : APFPaper5.K1.SideAndRing.St) : tallyOf [(a, b), (c, d)] = tallyOf [(a, d), (c, b)] := by
  rw [a_familys_tally_reads_its_first_rings_and_its_second_rings_and_not_how_they_are_paired [(a, b), (c, d)],
    a_familys_tally_reads_its_first_rings_and_its_second_rings_and_not_how_they_are_paired [(a, d), (c, b)]]
  funext v
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Pi.add_apply, Pi.zero_apply]
  ring

/-- **10. So where a family's records are its counts, by B01 how the rings of a family are paired into
contexts is no fact.** -/
theorem so_where_a_familys_records_are_its_counts_by_B01_how_the_rings_of_a_family_are_paired_into_contexts_is_no_fact
    {O ι : Type*} (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam))
    (a b c d : APFPaper5.K1.SideAndRing.St) : obj [(a, b), (c, d)] = obj [(a, d), (c, b)] :=
  APFOne.TheFamilyOnTheRing.so_where_a_familys_records_are_its_counts_by_B01_two_families_on_the_ring_of_one_tally_are_one
    obj ρ hB01 hcounts _ _ (two_contexts_with_their_second_rings_exchanged_hold_the_same_tally a b c d)

/-- **11. Exchanging the two rings of every context exchanges the two headings of the tally.** -/
theorem exchanging_the_two_rings_of_every_context_exchanges_the_two_headings_of_the_tally (fam : Family) :
    tallyOf (fam.map fun c => (c.2, c.1)) = fun v => tallyOf fam (!v.1, v.2.1, v.2.2) := by
  induction fam with
  | nil => funext v; simp [tallyOf]
  | cons c fam ih =>
    have e1 : tallyOf ((c :: fam).map fun c => (c.2, c.1)) =
        waysOf (c.2, c.1) + tallyOf (fam.map fun c => (c.2, c.1)) := by simp [tallyOf]
    have e2 : tallyOf (c :: fam) = waysOf c + tallyOf fam := by simp [tallyOf]
    rw [e1, e2, ih]
    funext v
    obtain ⟨h, x, y⟩ := v
    simp only [Pi.add_apply, waysOf, single]
    cases h <;> simp [add_comm]

/-- **12. A tally is some family's on the ring exactly when it has no entry below nought and as many ways on
each heading.** -/
theorem a_tally_is_some_familys_on_the_ring_exactly_when_it_has_no_entry_below_nought_and_as_many_ways_on_each_heading
    (n : Tally) :
    (∃ fam : Family, tallyOf fam = n) ↔ ((∀ w, 0 ≤ n w) ∧ countOn true n = countOn false n) := by
  have cadd : ∀ (h : Bool) (s t : Tally), countOn h (s + t) = countOn h s + countOn h t := by
    intro h s t
    simp only [countOn, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  have cw : ∀ (h : Bool) (c : Ctx2), countOn h (waysOf c) = 1 := by
    intro h c
    have e : waysOf c = single (true, c.1.2 3, c.1.2 7) + single (false, c.2.2 3, c.2.2 7) := rfl
    rw [e, cadd,
      APFSib.TalliesBelowNought.the_tally_of_one_way_holds_one_way_on_its_own_heading_and_none_on_the_other,
      APFSib.TalliesBelowNought.the_tally_of_one_way_holds_one_way_on_its_own_heading_and_none_on_the_other]
    cases h <;> simp
  have clen : ∀ (h : Bool) (fam : Family), countOn h (tallyOf fam) = (fam.length : ℤ) := by
    intro h fam
    induction fam with
    | nil => simp [tallyOf, countOn]
    | cons c fam ih =>
      have e : tallyOf (c :: fam) = waysOf c + tallyOf fam := by simp [tallyOf]
      rw [e, cadd, cw, ih, List.length_cons]
      push_cast
      ring
  constructor
  · rintro ⟨fam, rfl⟩
    refine ⟨fun w => ?_, by rw [clen, clen]⟩
    induction fam with
    | nil => simp [tallyOf]
    | cons c fam ih =>
      have e : tallyOf (c :: fam) = waysOf c + tallyOf fam := by simp [tallyOf]
      rw [e, Pi.add_apply]
      have h1 : 0 ≤ waysOf c w := by
        unfold waysOf
        exact add_nonneg (APFSib.TalliesBelowNought.the_tally_of_one_way_has_no_entry_below_nought _ _)
          (APFSib.TalliesBelowNought.the_tally_of_one_way_has_no_entry_below_nought _ _)
      linarith
  · rintro ⟨hn, heq⟩
    obtain ⟨fam0, h0⟩ :=
      (APFSib.TalliesBelowNought.a_tally_is_some_familys_exactly_when_it_has_no_entry_below_nought_and_as_many_ways_on_each_heading
        n).2 ⟨hn, heq⟩
    exact ⟨fam0.map fun c => (APFMark.Inside.readsCell c.1, APFMark.Inside.readsCell c.2),
      (APFOne.TheFamilyOnTheRing.off_the_chain_the_old_familys_tally_is_the_tally_of_its_modulators_read_on_the_ring
        fam0).symm.trans h0⟩

/-- **13. The turn in place by the unit keeps each of the two arms, and carries the first part to the
second.** -/
theorem the_turn_in_place_by_the_unit_keeps_each_of_the_two_arms_and_carries_the_first_part_to_the_second :
    (∀ q : Num4, q.y = 0 → q.z = 0 →
        (turnInPlace ⟨0, 1, 0, 0⟩ q).y = 0 ∧ (turnInPlace ⟨0, 1, 0, 0⟩ q).z = 0) ∧
      (∀ q : Num4, q.r = 0 → q.x = 0 →
        (turnInPlace ⟨0, 1, 0, 0⟩ q).r = 0 ∧ (turnInPlace ⟨0, 1, 0, 0⟩ q).x = 0) ∧
      (turnInPlace ⟨0, 1, 0, 0⟩ ⟨1, 0, 0, 0⟩).x = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hy hz
    rw [APFSib.TheOutputsReadAsSigns.the_turn_in_place_by_the_unit_written_out]
    simp [hy, hz]
  · intro q hr hx
    rw [APFSib.TheOutputsReadAsSigns.the_turn_in_place_by_the_unit_written_out]
    simp [hr, hx]
  · rw [APFSib.TheOutputsReadAsSigns.the_turn_in_place_by_the_unit_written_out]

end APFSib.TheEightChoices

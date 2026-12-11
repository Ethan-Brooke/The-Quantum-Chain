/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_the_family_at_a_point_its_tally_and_counts_are_the_only_readings_that_add_over_members_and_a_family_of_N_members_holds_just_the_numbers_with_parts_of_Ns_parity_from_minus_N_to_N
title: The family at a point. Its tally and its counts are the only readings that add over members; a settled
 context is fixed, as K1 reads it, by the ways it holds; and a family of N members holds just the numbers
 whose four parts each run from minus N to N in N's parity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 10:26 Pacific: "Proceed", to this seat's Next
 line: the index to version 8, then the family at a point (row 374) as a uniqueness question. A direction;
 not a ruling. The builder's row 374 (2026-12-04), status: "SUPPLIED definitions, each a typing choice of
 this seat and none ruled: that a family of contexts at a point is a finite list of contexts of two
 modulators; that the ways one context holds are the way its first modulator reads on the first heading and
 the way its second reads on the second; that the tally a family holds is those ways counted over its
 members; and that a count ... is summed over its members and over pairs of its members". Record 107: a
 place is the family of contexts at a point. 19 November 09:43 HST: what is counted where ways meet is the
 ways one at a time and two at a time. Call 8 (record 109, yes): the context of marks at a point is two
 modulators. Call 9: held. Record 116 (2026-12-05 10:09): the chain's end at a place is "the held object is
 its number". ON FILE AND USED AS LEMMAS: the builder's rows 353 (a settled state and its input are fixed by
 its two outputs), 374 and 375 (statement 2: a family's number is the sum of its members'); this seat's
 helper of row 402. ON FILE AND SET BESIDE THIS: row 373, statements 6 to 8 (one context reads one or minus
 one in each part); row 375, statements 3, 6 and 7; row 405, statement 7 (which tallies are families');
 this seat's file of 2026-12-01 (which numbers are numbers of tallies).
status: PROVED, of SUPPLIED data: the builder's family of contexts of two modulators at a point and this
 seat's tallies. Nothing is derived from the six inputs.
statement: in words. "Adds over members" is said of two families set end to end.
 1. The tally of a family is the only reading of families as tallies that adds over members and gives one
    context its ways.
 2. A count one way at a time is the only reading that adds over members and counts one context by the table.
 3. A count two ways at a time is the only reading that adds over members on each side and counts two
    contexts by the table.
 4. A settled context is fixed, as K1 reads it, by the ways it holds.
 5. A list of whole numbers that are each one or minus one has a sum of the list's length in parity, from
    minus its length to its length.
 6. The number of a family with one more member is its number with that member's number added, part by part.
 7. A family of N members holds exactly the numbers whose four parts each run from minus N to N and differ
    from N by an even number.
 8. So a four-part whole number is the number of some family exactly when its parts are all odd or all even.
note: What it shows, for row 374 as a uniqueness question. Three of its five choices are fixed by the
 other two and by adding over members: the tally (statement 1) and the two counts (statements 2 and 3).
 The ways of a context lose nothing that K1 reads of a settled context (statement 4). What a family of
 contexts of two modulators can hold, as a number, is settled exactly (statements 7 and 8); with record
 116 that is what a held object at a point can be. WHAT IT DOES NOT SHOW. That a place is a family: record
 107. That a context is two modulators: call 8. That a context of one modulator is or is not a member:
 call 9, held; statement 8 is of families as row 374 types them. That the first modulator sits on the first
 heading: a labelling. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_lead_L8_on_families_at_a_point_Qs_added_words_say_exactly_that_a_making_reads_a_family_only_through_its_number_and_the_pole_with_nothing_else_held_has_no_family_at_it
import Theorems.Thm_APFPaper5_K1_a_settled_state_of_Spencer_Browns_modulator_is_fixed_by_its_two_outputs_and_on_Sibs_tallies_what_the_number_does_not_see_is_ways_tallied_with_their_reverses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TheFamilyAtAPoint

open LawsOfForm APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays APFOne.FamilyAtAPoint APFSib.TallyThm
  APFPaper5.K1.SettledByTwoOutputs APFSib.QsAddedWordsOnAFamily

/-- **1. The tally of a family is the only reading of families as tallies that adds over members and gives one
context its ways.** -/
theorem the_tally_of_a_family_is_the_only_reading_that_adds_over_members_and_gives_one_context_its_ways
    (T : Family → Tally) (hadd : ∀ f g : Family, T (f ++ g) = T f + T g) (h1 : ∀ c, T [c] = waysOf c)
    (fam : Family) : T fam = tallyOf fam := by
  have h0 : T [] = 0 := by
    have e := hadd [] []
    simp only [List.append_nil] at e
    exact (add_eq_left.1 e.symm)
  induction fam with
  | nil => rw [h0]; simp [tallyOf]
  | cons c fam ih =>
    have e : tallyOf (c :: fam) = waysOf c + tallyOf fam := by simp [tallyOf]
    have e2 : T (c :: fam) = T [c] + T fam := hadd [c] fam
    rw [e2, h1, ih, e]

/-- **2. A count one way at a time is the only reading that adds over members and counts one context by the
table.** -/
theorem a_count_one_way_at_a_time_is_the_only_reading_that_adds_over_members_and_counts_one_context_by_the_table
    (P : UWay → UWay → ℤ) (m : Tally) (K : Family → ℤ) (hadd : ∀ f g : Family, K (f ++ g) = K f + K g)
    (h1 : ∀ c, K [c] = ∑ v, ∑ v', waysOf c v * P v v' * m v') (fam : Family) :
    K fam = countOne P m fam := by
  have h0 : K [] = 0 := by
    have e := hadd [] []
    simp only [List.append_nil] at e
    linarith
  induction fam with
  | nil => rw [h0]; simp [countOne]
  | cons c fam ih =>
    have e : countOne P m (c :: fam) = (∑ v, ∑ v', waysOf c v * P v v' * m v') + countOne P m fam := by
      simp [countOne]
    have e2 : K (c :: fam) = K [c] + K fam := hadd [c] fam
    rw [e2, h1, ih, e]

/-- **3. A count two ways at a time is the only reading that adds over members on each side and counts two
contexts by the table.** -/
theorem a_count_two_ways_at_a_time_is_the_only_reading_that_adds_over_members_on_each_side_and_counts_two_contexts_by_the_table
    (P : UWay → UWay → ℤ) (B : Family → Family → ℤ)
    (hl : ∀ f g h : Family, B (f ++ g) h = B f h + B g h)
    (hr : ∀ f g h : Family, B f (g ++ h) = B f g + B f h)
    (h1 : ∀ c c', B [c] [c'] = ∑ v, ∑ v', waysOf c v * P v v' * waysOf c' v') (fam : Family) :
    B fam fam = countTwo P fam := by
  have l0 : ∀ h : Family, B [] h = 0 := by
    intro h
    have e := hl [] [] h
    simp only [List.append_nil] at e
    linarith
  have r0 : ∀ f : Family, B f [] = 0 := by
    intro f
    have e := hr f [] []
    simp only [List.append_nil] at e
    linarith
  have one : ∀ (c : St modulator × St modulator) (g : Family),
      B [c] g = (g.map fun c' => ∑ v, ∑ v', waysOf c v * P v v' * waysOf c' v').sum := by
    intro c g
    induction g with
    | nil => rw [r0]; simp
    | cons c' g ih =>
      have e2 : B [c] (c' :: g) = B [c] [c'] + B [c] g := hr [c] [c'] g
      rw [e2, h1, ih]
      simp
  have all : ∀ f g : Family,
      B f g = (f.map fun c => (g.map fun c' => ∑ v, ∑ v', waysOf c v * P v v' * waysOf c' v').sum).sum := by
    intro f g
    induction f with
    | nil => rw [l0]; simp
    | cons c f ih =>
      have e2 : B (c :: f) g = B [c] g + B f g := hl [c] f g
      rw [e2, one, ih]
      simp
  rw [all fam fam]
  rfl

/-- **4. A settled context is fixed, as K1 reads it, by the ways it holds.** -/
theorem a_settled_context_is_fixed_as_K1_reads_it_by_the_ways_it_holds
    (c c' : St modulator × St modulator)
    (h1 : APFPaper5.K1.SideAndRing.held (readsCell c.1)) (h2 : APFPaper5.K1.SideAndRing.held (readsCell c.2))
    (h1' : APFPaper5.K1.SideAndRing.held (readsCell c'.1))
    (h2' : APFPaper5.K1.SideAndRing.held (readsCell c'.2))
    (h : waysOf c = waysOf c') : readsCell c.1 = readsCell c'.1 ∧ readsCell c.2 = readsCell c'.2 := by
  have key : ∀ (a b a' b' p q p' q' : Bool),
      (fun v : UWay => single (true, a, b) v + single (false, p, q) v) =
        (fun v : UWay => single (true, a', b') v + single (false, p', q') v) →
      a = a' ∧ b = b' ∧ p = p' ∧ q = q' := by
    intro a b a' b' p q p' q' hh
    have e1 := congrFun hh (true, a, b)
    have e2 := congrFun hh (false, p, q)
    revert e1 e2
    cases a <;> cases b <;> cases a' <;> cases b' <;> cases p <;> cases q <;> cases p' <;> cases q' <;>
      simp [single]
  obtain ⟨e3, e7, f3, f7⟩ := key _ _ _ _ _ _ _ _ h
  obtain ⟨a1, a2⟩ := a_settled_state_and_its_input_are_fixed_by_its_two_outputs _ _ _ _ h1 h1' e3 e7
  obtain ⟨b1, b2⟩ := a_settled_state_and_its_input_are_fixed_by_its_two_outputs _ _ _ _ h2 h2' f3 f7
  exact ⟨Prod.ext a1 a2, Prod.ext b1 b2⟩

/-- **5. A list of whole numbers that are each one or minus one has a sum of the list's length in parity, from
minus its length to its length.** -/
theorem a_list_of_ones_and_minus_ones_sums_to_its_length_in_parity_from_minus_its_length_to_its_length
    (L : List ℤ) (h : ∀ a ∈ L, a = 1 ∨ a = -1) :
    (2 : ℤ) ∣ (L.length : ℤ) - L.sum ∧ -(L.length : ℤ) ≤ L.sum ∧ L.sum ≤ (L.length : ℤ) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨d, lo, hi⟩ := ih (fun b hb => h b (by simp [hb]))
    have ha := h a (by simp)
    simp only [List.sum_cons, List.length_cons]
    push_cast
    rcases ha with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **6. The number of a family with one more member is its number with that member's number added, part by
part.** -/
theorem the_number_of_a_family_with_one_more_member_is_its_number_with_that_members_number_added
    (c : St modulator × St modulator) (fam : Family) :
    (numT (tallyOf (c :: fam))).r = (numOfTwo c.1 c.2).r + (numT (tallyOf fam)).r ∧
      (numT (tallyOf (c :: fam))).x = (numOfTwo c.1 c.2).x + (numT (tallyOf fam)).x ∧
      (numT (tallyOf (c :: fam))).y = (numOfTwo c.1 c.2).y + (numT (tallyOf fam)).y ∧
      (numT (tallyOf (c :: fam))).z = (numOfTwo c.1 c.2).z + (numT (tallyOf fam)).z := by
  obtain ⟨a1, a2, a3, a4⟩ := a_familys_tally_has_as_its_number_the_sum_of_its_members_numbers (c :: fam)
  obtain ⟨b1, b2, b3, b4⟩ := a_familys_tally_has_as_its_number_the_sum_of_its_members_numbers fam
  rw [a1, a2, a3, a4, b1, b2, b3, b4]
  simp

/-- **7. A family of N members holds exactly the numbers whose four parts each run from minus N to N and
differ from N by an even number.** -/
theorem a_family_of_N_members_holds_exactly_the_numbers_whose_parts_run_from_minus_N_to_N_in_Ns_parity
    (N : ℕ) (q : Num4) :
    (∃ fam : Family, fam.length = N ∧ numT (tallyOf fam) = q) ↔
      (((2 : ℤ) ∣ (N : ℤ) - q.r ∧ -(N : ℤ) ≤ q.r ∧ q.r ≤ N) ∧
        ((2 : ℤ) ∣ (N : ℤ) - q.x ∧ -(N : ℤ) ≤ q.x ∧ q.x ≤ N) ∧
        ((2 : ℤ) ∣ (N : ℤ) - q.y ∧ -(N : ℤ) ≤ q.y ∧ q.y ≤ N) ∧
        ((2 : ℤ) ∣ (N : ℤ) - q.z ∧ -(N : ℤ) ≤ q.z ∧ q.z ≤ N)) := by
  have hsg : ∀ b : Bool, signZ b = 1 ∨ signZ b = -1 := by
    intro b
    cases b <;> simp [signZ]
  constructor
  · rintro ⟨fam, rfl, rfl⟩
    obtain ⟨a1, a2, a3, a4⟩ := a_familys_tally_has_as_its_number_the_sum_of_its_members_numbers fam
    rw [a1, a2, a3, a4]
    have len : ∀ f : (St modulator × St modulator) → ℤ, ((fam.map f).length : ℤ) = (fam.length : ℤ) := by
      intro f
      simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e := a_list_of_ones_and_minus_ones_sums_to_its_length_in_parity_from_minus_its_length_to_its_length
        (fam.map fun c => (numOfTwo c.1 c.2).r) (by
          intro a ha
          obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
          exact hsg _)
      rw [len] at e
      exact e
    · have e := a_list_of_ones_and_minus_ones_sums_to_its_length_in_parity_from_minus_its_length_to_its_length
        (fam.map fun c => (numOfTwo c.1 c.2).x) (by
          intro a ha
          obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
          exact hsg _)
      rw [len] at e
      exact e
    · have e := a_list_of_ones_and_minus_ones_sums_to_its_length_in_parity_from_minus_its_length_to_its_length
        (fam.map fun c => (numOfTwo c.1 c.2).y) (by
          intro a ha
          obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
          exact hsg _)
      rw [len] at e
      exact e
    · have e := a_list_of_ones_and_minus_ones_sums_to_its_length_in_parity_from_minus_its_length_to_its_length
        (fam.map fun c => (numOfTwo c.1 c.2).z) (by
          intro a ha
          obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
          exact hsg _)
      rw [len] at e
      exact e
  · obtain ⟨s, hs⟩ := every_two_outputs_are_read_from_some_state_of_the_modulator
    have step : ∀ (M : ℕ) (r : ℤ), (2 : ℤ) ∣ ((M : ℤ) + 1) - r → -((M : ℤ) + 1) ≤ r → r ≤ (M : ℤ) + 1 →
        (2 : ℤ) ∣ (M : ℤ) - (r - signZ (decide (r < 0))) ∧ -(M : ℤ) ≤ r - signZ (decide (r < 0)) ∧
          r - signZ (decide (r < 0)) ≤ (M : ℤ) := by
      intro M r d lo hi
      have hcase : (r < 0 ∧ signZ (decide (r < 0)) = -1) ∨ (0 ≤ r ∧ signZ (decide (r < 0)) = 1) := by
        by_cases hneg : r < 0
        · left
          exact ⟨hneg, by simp [signZ, hneg]⟩
        · right
          exact ⟨not_lt.1 hneg, by simp [signZ, hneg]⟩
      rcases hcase with ⟨hneg, e⟩ | ⟨hpos, e⟩ <;> rw [e] <;> refine ⟨?_, ?_, ?_⟩ <;> omega
    have key : ∀ (M : ℕ) (r x y z : ℤ),
        ((2 : ℤ) ∣ (M : ℤ) - r ∧ -(M : ℤ) ≤ r ∧ r ≤ M) → ((2 : ℤ) ∣ (M : ℤ) - x ∧ -(M : ℤ) ≤ x ∧ x ≤ M) →
        ((2 : ℤ) ∣ (M : ℤ) - y ∧ -(M : ℤ) ≤ y ∧ y ≤ M) → ((2 : ℤ) ∣ (M : ℤ) - z ∧ -(M : ℤ) ≤ z ∧ z ≤ M) →
        ∃ fam : Family, fam.length = M ∧ (numT (tallyOf fam)).r = r ∧ (numT (tallyOf fam)).x = x ∧
          (numT (tallyOf fam)).y = y ∧ (numT (tallyOf fam)).z = z := by
      intro M
      induction M with
      | zero =>
        intro r x y z hr hx hy hz
        refine ⟨[], rfl, ?_, ?_, ?_, ?_⟩
        · rw [(a_familys_tally_has_as_its_number_the_sum_of_its_members_numbers []).1]
          simp at hr ⊢
          omega
        · rw [(a_familys_tally_has_as_its_number_the_sum_of_its_members_numbers []).2.1]
          simp at hx ⊢
          omega
        · rw [(a_familys_tally_has_as_its_number_the_sum_of_its_members_numbers []).2.2.1]
          simp at hy ⊢
          omega
        · rw [(a_familys_tally_has_as_its_number_the_sum_of_its_members_numbers []).2.2.2]
          simp at hz ⊢
          omega
      | succ M ih =>
        intro r x y z hr hx hy hz
        have cr : (2 : ℤ) ∣ ((M : ℤ) + 1) - r ∧ -((M : ℤ) + 1) ≤ r ∧ r ≤ (M : ℤ) + 1 := by
          have e := hr
          push_cast at e
          exact e
        have cx : (2 : ℤ) ∣ ((M : ℤ) + 1) - x ∧ -((M : ℤ) + 1) ≤ x ∧ x ≤ (M : ℤ) + 1 := by
          have e := hx
          push_cast at e
          exact e
        have cy : (2 : ℤ) ∣ ((M : ℤ) + 1) - y ∧ -((M : ℤ) + 1) ≤ y ∧ y ≤ (M : ℤ) + 1 := by
          have e := hy
          push_cast at e
          exact e
        have cz : (2 : ℤ) ∣ ((M : ℤ) + 1) - z ∧ -((M : ℤ) + 1) ≤ z ∧ z ≤ (M : ℤ) + 1 := by
          have e := hz
          push_cast at e
          exact e
        obtain ⟨fam, hl, fr, fx, fy, fz⟩ := ih _ _ _ _ (step M r cr.1 cr.2.1 cr.2.2)
          (step M x cx.1 cx.2.1 cx.2.2) (step M y cy.1 cy.2.1 cy.2.2) (step M z cz.1 cz.2.1 cz.2.2)
        refine ⟨(s (decide (r < 0)) (decide (x < 0)), s (decide (y < 0)) (decide (z < 0))) :: fam, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hl]
        · rw [(the_number_of_a_family_with_one_more_member_is_its_number_with_that_members_number_added _ fam).1,
            fr]
          show signZ ((readsCell (s (decide (r < 0)) (decide (x < 0)))).2 3) + (r - signZ (decide (r < 0))) = r
          rw [(hs _ _).1]
          ring
        · rw [(the_number_of_a_family_with_one_more_member_is_its_number_with_that_members_number_added _ fam).2.1,
            fx]
          show signZ ((readsCell (s (decide (r < 0)) (decide (x < 0)))).2 7) + (x - signZ (decide (x < 0))) = x
          rw [(hs _ _).2]
          ring
        · rw [(the_number_of_a_family_with_one_more_member_is_its_number_with_that_members_number_added _ fam).2.2.1,
            fy]
          show signZ ((readsCell (s (decide (y < 0)) (decide (z < 0)))).2 3) + (y - signZ (decide (y < 0))) = y
          rw [(hs _ _).1]
          ring
        · rw [(the_number_of_a_family_with_one_more_member_is_its_number_with_that_members_number_added _ fam).2.2.2,
            fz]
          show signZ ((readsCell (s (decide (y < 0)) (decide (z < 0)))).2 7) + (z - signZ (decide (z < 0))) = z
          rw [(hs _ _).2]
          ring
    rintro ⟨hr, hx, hy, hz⟩
    obtain ⟨fam, hl, fr, fx, fy, fz⟩ := key N q.r q.x q.y q.z hr hx hy hz
    exact ⟨fam, hl, Num4.ext fr fx fy fz⟩

/-- **8. So a four-part whole number is the number of some family exactly when its parts are all odd or all
even.** -/
theorem so_a_four_part_whole_number_is_the_number_of_some_family_exactly_when_its_parts_are_all_odd_or_all_even
    (q : Num4) :
    (∃ fam : Family, numT (tallyOf fam) = q) ↔
      ((2 : ℤ) ∣ q.r - q.x ∧ (2 : ℤ) ∣ q.r - q.y ∧ (2 : ℤ) ∣ q.r - q.z) := by
  constructor
  · rintro ⟨fam, hq⟩
    obtain ⟨⟨dr, _, _⟩, ⟨dx, _, _⟩, ⟨dy, _, _⟩, ⟨dz, _, _⟩⟩ :=
      (a_family_of_N_members_holds_exactly_the_numbers_whose_parts_run_from_minus_N_to_N_in_Ns_parity
        fam.length q).1 ⟨fam, rfl, hq⟩
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro ⟨dx, dy, dz⟩
    obtain ⟨fam, _, hq⟩ :=
      (a_family_of_N_members_holds_exactly_the_numbers_whose_parts_run_from_minus_N_to_N_in_Ns_parity
        (q.r.natAbs + q.x.natAbs + q.y.natAbs + q.z.natAbs + q.r.natAbs) q).2 (by
          have ar := Int.natAbs_eq q.r
          have ax := Int.natAbs_eq q.x
          have ay := Int.natAbs_eq q.y
          have az := Int.natAbs_eq q.z
          refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> omega)
    exact ⟨fam, hq⟩

end APFSib.TheFamilyAtAPoint

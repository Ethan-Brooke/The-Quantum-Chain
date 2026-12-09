/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_on_Spencer_Browns_ring_a_familys_tally_and_counts_are_the_only_readings_that_add_over_members_and_which_numbers_a_family_and_a_field_of_families_of_held_rings_hold
title: On Spencer-Brown's ring. A family's tally and counts are the only readings that add over members; a
 family of N members holds just the numbers with parts of N's parity from minus N to N; and a field of
 families of held rings is in step with exactly the fields whose parts are all odd or all even
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 12:40 Pacific: "proceed", to this seat's Next
 line of 12:37: "the port to the ring and the two second builds". A direction; not a ruling. Record 117, as
 the builder records it (the author to the builder, 12:08: "The first coordinate and proceed"): the family
 is to be rebuilt on Spencer-Brown's ring directly. The builder's MSG 088 (12:12), point 2, the split:
 "Yours, if you will: your results ported to the ring family. Row 411, statements 1 to 3, 7 and 8 ... Row
 412, statements 6 to 8. Row 409, statements 6 and 7, if they still bear." His MSG 089 (12:20), point 3.
 ON FILE AND USED AS LEMMAS: the builder's row 414 (the definitions), row 415 (statements 1 and 6), row
 353 and row 410 (statement 1); this seat's row 411 (statement 5, a fact of lists of whole numbers).
 ON FILE AND SET BESIDE THIS: this seat's rows 411 and 412, which say the same of the family typed on the
 world of marks; the builder's row 415, statements 2 and 3, which are this seat's row 409, statements 6
 and 7, on the ring, so those two are not typed again here.
status: PROVED, of SUPPLIED data: the builder's family on Spencer-Brown's ring (row 414) and K1's ring with
 its knock and its held states. No definition is added. Nothing is derived from the six inputs.
statement: in words. A context is two rings; its ways are outputs 3 and 7 of each (row 414).
 1. The tally of a family is the only reading of families as tallies that adds over members and gives one
    context its ways.
 2. A count one way at a time is the only reading that adds over members and counts one context by the
    table.
 3. A count two ways at a time is the only reading that adds over members on each side and counts two
    contexts by the table.
 4. A context of two held rings is fixed by the ways it holds.
 5. Every pair of outputs is held by some held ring.
 6. Every family has a family of held rings, as long, with the same tally.
 7. The number of one context is the signs of its four outputs.
 8. The number of a family with one more member is its number with that member's signs added.
 9. A family of N members holds exactly the numbers whose four parts each run from minus N to N and differ
    from N by an even number.
 10. So a four-part whole number is the number of some family exactly when its parts are all odd or all
    even.
 11. A field of numbers is in step with some field of families of held rings exactly when, at every point,
    its four parts are all odd or all even.
 12. A field of numbers is in step with some field of one context of held rings at each point exactly when,
    at every point, each of its four parts is one or minus one.
 13. A step of fields of families that is alike everywhere, works one point at a time and knocks every ring
    of a family, is the knock of every ring at every point; and a reading alike everywhere, one point at a
    time, that reads a family as its tally's number, reads that at every point.
 14. A held ring knocked twice is held, with both outputs turned over.
note: What it shows. On the ring family of row 414, `tallyOf`, `countOne` and `countTwo` are again fixed by
 adding over members (statements 1 to 3), as this seat's row 411 showed of the family on the world of
 marks. Which numbers a place can hold is the same as there (statements 9 and 10), and so is which fields
 are in step (statements 11 and 12). On the ring a held context is fixed outright by its ways (statement
 4); on the world of marks only what K1 reads of it was. WHAT IT DOES NOT SHOW. That a context is two
 rings, that its ways are outputs 3 and 7 on two headings, or that a family is a list of contexts: those
 are row 414's `Ctx2`, `waysOf` and `Family`, and stay chosen. That a count adds over members: 19 November
 09:43 as row 374 reads it. That a field of families is in step with the grid's field: call 8 said of a
 family, a reading. The grid's rule is not read here. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose

set_option autoImplicit false

namespace APFSib.OnTheRing

open LawsOfForm APFPaper6.TurnRule3 APFSib.UnitWays APFOne.FamilyOnTheRing APFSib.TallyThm
open APFPaper5.K1.SideAndRing (held knock)
open APFMark.Inside (signZ)

/-- **1. The tally of a family is the only reading of families as tallies that adds over members and gives one
context its ways.** -/
theorem on_the_ring_the_tally_of_a_family_is_the_only_reading_that_adds_over_members_and_gives_one_context_its_ways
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
theorem on_the_ring_a_count_one_way_at_a_time_is_the_only_reading_that_adds_over_members_and_counts_one_context_by_the_table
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
theorem on_the_ring_a_count_two_ways_at_a_time_is_the_only_reading_that_adds_over_members_on_each_side_and_counts_two_contexts_by_the_table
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
  have one : ∀ (c : Ctx2) (g : Family),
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

/-- **4. A context of two held rings is fixed by the ways it holds.** -/
theorem a_context_of_two_held_rings_is_fixed_by_the_ways_it_holds (c c' : Ctx2)
    (h1 : held c.1) (h2 : held c.2) (h1' : held c'.1) (h2' : held c'.2)
    (h : waysOf c = waysOf c') : c = c' := by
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
  obtain ⟨a1, a2⟩ :=
    APFPaper5.K1.SettledByTwoOutputs.a_settled_state_and_its_input_are_fixed_by_its_two_outputs _ _ _ _ h1 h1' e3 e7
  obtain ⟨b1, b2⟩ :=
    APFPaper5.K1.SettledByTwoOutputs.a_settled_state_and_its_input_are_fixed_by_its_two_outputs _ _ _ _ h2 h2' f3 f7
  exact Prod.ext (Prod.ext a1 a2) (Prod.ext b1 b2)

/-- **5. Every pair of outputs is held by some held ring.** -/
theorem every_pair_of_outputs_is_held_by_some_held_ring :
    ∃ s : Bool → Bool → APFPaper5.K1.SideAndRing.St, ∀ a b : Bool,
      held (s a b) ∧ (s a b).2 3 = a ∧ (s a b).2 7 = b := by
  refine ⟨fun a b => (decide (a = b),
      if a
        then (if b then ![false, true, false, true, false, false, false, true]
          else ![true, false, false, true, false, false, true, false])
        else (if b then ![false, false, true, false, true, false, false, true]
          else ![false, false, true, false, false, true, true, false])), ?_⟩
  intro a b
  cases a <;> cases b <;> refine ⟨?_, ?_, ?_⟩ <;>
    first
      | rfl
      | (show eightStep _ _ = _; funext i; fin_cases i <;> rfl)

/-- **6. Every family has a family of held rings, as long, with the same tally.** -/
theorem every_family_on_the_ring_has_a_family_of_held_rings_as_long_with_the_same_tally (fam : Family) :
    ∃ fam' : Family, fam'.length = fam.length ∧ (∀ c ∈ fam', held c.1 ∧ held c.2) ∧
      tallyOf fam' = tallyOf fam := by
  obtain ⟨s, hs⟩ := every_pair_of_outputs_is_held_by_some_held_ring
  induction fam with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | cons c fam ih =>
    obtain ⟨fam', hl, hset, ht⟩ := ih
    refine ⟨(s (c.1.2 3) (c.1.2 7), s (c.2.2 3) (c.2.2 7)) :: fam', by simp [hl], ?_, ?_⟩
    · intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hin
      · exact ⟨(hs _ _).1, (hs _ _).1⟩
      · exact hset c' hin
    · have e1 : tallyOf ((s (c.1.2 3) (c.1.2 7), s (c.2.2 3) (c.2.2 7)) :: fam') =
          waysOf (s (c.1.2 3) (c.1.2 7), s (c.2.2 3) (c.2.2 7)) + tallyOf fam' := by simp [tallyOf]
      have e2 : tallyOf (c :: fam) = waysOf c + tallyOf fam := by simp [tallyOf]
      have e3 : waysOf (s (c.1.2 3) (c.1.2 7), s (c.2.2 3) (c.2.2 7)) = waysOf c := by
        funext v
        show single (true, (s (c.1.2 3) (c.1.2 7)).2 3, (s (c.1.2 3) (c.1.2 7)).2 7) v +
            single (false, (s (c.2.2 3) (c.2.2 7)).2 3, (s (c.2.2 3) (c.2.2 7)).2 7) v =
          single (true, c.1.2 3, c.1.2 7) v + single (false, c.2.2 3, c.2.2 7) v
        rw [(hs _ _).2.1, (hs _ _).2.2, (hs _ _).2.1, (hs _ _).2.2]
      rw [e1, e2, e3, ht]

/-- **7. The number of one context is the signs of its four outputs.** -/
theorem the_number_of_one_context_of_two_rings_is_the_signs_of_its_four_outputs (c : Ctx2) :
    numT (waysOf c) = ⟨signZ (c.1.2 3), signZ (c.1.2 7), signZ (c.2.2 3), signZ (c.2.2 7)⟩ := by
  have key : ∀ a b p q : Bool,
      numT (fun v : UWay => single (true, a, b) v + single (false, p, q) v) =
        ⟨signZ a, signZ b, signZ p, signZ q⟩ := by
    intro a b p q
    ext <;> simp only [numT_r, numT_x, numT_y, numT_z] <;>
      cases a <;> cases b <;> cases p <;> cases q <;> simp [single, signZ]
  exact key _ _ _ _

/-- **8. The number of a family with one more member is its number with that member's signs added.** -/
theorem on_the_ring_the_number_of_a_family_with_one_more_member_is_its_number_with_that_members_signs_added
    (c : Ctx2) (fam : Family) :
    (numT (tallyOf (c :: fam))).r = signZ (c.1.2 3) + (numT (tallyOf fam)).r ∧
      (numT (tallyOf (c :: fam))).x = signZ (c.1.2 7) + (numT (tallyOf fam)).x ∧
      (numT (tallyOf (c :: fam))).y = signZ (c.2.2 3) + (numT (tallyOf fam)).y ∧
      (numT (tallyOf (c :: fam))).z = signZ (c.2.2 7) + (numT (tallyOf fam)).z := by
  obtain ⟨a1, a2, a3, a4⟩ :=
    APFOne.TheFamilyOnTheRing.a_familys_tally_on_the_ring_has_as_its_number_the_sum_of_its_members_numbers (c :: fam)
  obtain ⟨b1, b2, b3, b4⟩ :=
    APFOne.TheFamilyOnTheRing.a_familys_tally_on_the_ring_has_as_its_number_the_sum_of_its_members_numbers fam
  rw [a1, a2, a3, a4, b1, b2, b3, b4]
  simp [the_number_of_one_context_of_two_rings_is_the_signs_of_its_four_outputs]

/-- **9. A family of N members holds exactly the numbers whose four parts each run from minus N to N and
differ from N by an even number.** -/
theorem on_the_ring_a_family_of_N_members_holds_exactly_the_numbers_whose_parts_run_from_minus_N_to_N_in_Ns_parity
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
    obtain ⟨a1, a2, a3, a4⟩ :=
      APFOne.TheFamilyOnTheRing.a_familys_tally_on_the_ring_has_as_its_number_the_sum_of_its_members_numbers fam
    rw [a1, a2, a3, a4]
    have len : ∀ f : Ctx2 → ℤ, ((fam.map f).length : ℤ) = (fam.length : ℤ) := by
      intro f
      simp
    have one : ∀ c : Ctx2, ((numT (waysOf c)).r = 1 ∨ (numT (waysOf c)).r = -1) ∧
        ((numT (waysOf c)).x = 1 ∨ (numT (waysOf c)).x = -1) ∧
        ((numT (waysOf c)).y = 1 ∨ (numT (waysOf c)).y = -1) ∧
        ((numT (waysOf c)).z = 1 ∨ (numT (waysOf c)).z = -1) := by
      intro c
      rw [the_number_of_one_context_of_two_rings_is_the_signs_of_its_four_outputs c]
      exact ⟨hsg _, hsg _, hsg _, hsg _⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e := APFSib.TheFamilyAtAPoint.a_list_of_ones_and_minus_ones_sums_to_its_length_in_parity_from_minus_its_length_to_its_length
        (fam.map fun c => (numT (waysOf c)).r) (by
          intro a ha
          obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
          exact (one c).1)
      rw [len] at e
      exact e
    · have e := APFSib.TheFamilyAtAPoint.a_list_of_ones_and_minus_ones_sums_to_its_length_in_parity_from_minus_its_length_to_its_length
        (fam.map fun c => (numT (waysOf c)).x) (by
          intro a ha
          obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
          exact (one c).2.1)
      rw [len] at e
      exact e
    · have e := APFSib.TheFamilyAtAPoint.a_list_of_ones_and_minus_ones_sums_to_its_length_in_parity_from_minus_its_length_to_its_length
        (fam.map fun c => (numT (waysOf c)).y) (by
          intro a ha
          obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
          exact (one c).2.2.1)
      rw [len] at e
      exact e
    · have e := APFSib.TheFamilyAtAPoint.a_list_of_ones_and_minus_ones_sums_to_its_length_in_parity_from_minus_its_length_to_its_length
        (fam.map fun c => (numT (waysOf c)).z) (by
          intro a ha
          obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
          exact (one c).2.2.2)
      rw [len] at e
      exact e
  · obtain ⟨s, hs⟩ := every_pair_of_outputs_is_held_by_some_held_ring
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
        · rw [(APFOne.TheFamilyOnTheRing.a_familys_tally_on_the_ring_has_as_its_number_the_sum_of_its_members_numbers []).1]
          simp at hr ⊢
          omega
        · rw [(APFOne.TheFamilyOnTheRing.a_familys_tally_on_the_ring_has_as_its_number_the_sum_of_its_members_numbers []).2.1]
          simp at hx ⊢
          omega
        · rw [(APFOne.TheFamilyOnTheRing.a_familys_tally_on_the_ring_has_as_its_number_the_sum_of_its_members_numbers []).2.2.1]
          simp at hy ⊢
          omega
        · rw [(APFOne.TheFamilyOnTheRing.a_familys_tally_on_the_ring_has_as_its_number_the_sum_of_its_members_numbers []).2.2.2]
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
        · rw [(on_the_ring_the_number_of_a_family_with_one_more_member_is_its_number_with_that_members_signs_added _ fam).1,
            fr]
          show signZ ((s (decide (r < 0)) (decide (x < 0))).2 3) + (r - signZ (decide (r < 0))) = r
          rw [(hs _ _).2.1]
          ring
        · rw [(on_the_ring_the_number_of_a_family_with_one_more_member_is_its_number_with_that_members_signs_added _ fam).2.1,
            fx]
          show signZ ((s (decide (r < 0)) (decide (x < 0))).2 7) + (x - signZ (decide (x < 0))) = x
          rw [(hs _ _).2.2]
          ring
        · rw [(on_the_ring_the_number_of_a_family_with_one_more_member_is_its_number_with_that_members_signs_added _ fam).2.2.1,
            fy]
          show signZ ((s (decide (y < 0)) (decide (z < 0))).2 3) + (y - signZ (decide (y < 0))) = y
          rw [(hs _ _).2.1]
          ring
        · rw [(on_the_ring_the_number_of_a_family_with_one_more_member_is_its_number_with_that_members_signs_added _ fam).2.2.2,
            fz]
          show signZ ((s (decide (y < 0)) (decide (z < 0))).2 7) + (z - signZ (decide (z < 0))) = z
          rw [(hs _ _).2.2]
          ring
    rintro ⟨hr, hx, hy, hz⟩
    obtain ⟨fam, hl, fr, fx, fy, fz⟩ := key N q.r q.x q.y q.z hr hx hy hz
    exact ⟨fam, hl, Num4.ext fr fx fy fz⟩

/-- **10. So a four-part whole number is the number of some family exactly when its parts are all odd or all
even.** -/
theorem on_the_ring_a_four_part_whole_number_is_the_number_of_some_family_exactly_when_its_parts_are_all_odd_or_all_even
    (q : Num4) :
    (∃ fam : Family, numT (tallyOf fam) = q) ↔
      ((2 : ℤ) ∣ q.r - q.x ∧ (2 : ℤ) ∣ q.r - q.y ∧ (2 : ℤ) ∣ q.r - q.z) := by
  constructor
  · rintro ⟨fam, hq⟩
    obtain ⟨⟨dr, _, _⟩, ⟨dx, _, _⟩, ⟨dy, _, _⟩, ⟨dz, _, _⟩⟩ :=
      (on_the_ring_a_family_of_N_members_holds_exactly_the_numbers_whose_parts_run_from_minus_N_to_N_in_Ns_parity
        fam.length q).1 ⟨fam, rfl, hq⟩
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro ⟨dx, dy, dz⟩
    obtain ⟨fam, _, hq⟩ :=
      (on_the_ring_a_family_of_N_members_holds_exactly_the_numbers_whose_parts_run_from_minus_N_to_N_in_Ns_parity
        (q.r.natAbs + q.x.natAbs + q.y.natAbs + q.z.natAbs + q.r.natAbs) q).2 (by
          have ar := Int.natAbs_eq q.r
          have ax := Int.natAbs_eq q.x
          have ay := Int.natAbs_eq q.y
          have az := Int.natAbs_eq q.z
          refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> omega)
    exact ⟨fam, hq⟩

/-- **11. A field of numbers is in step with some field of families of held rings exactly when, at every
point, its four parts are all odd or all even.** -/
theorem a_field_of_numbers_is_in_step_with_some_field_of_families_of_held_rings_exactly_when_its_parts_are_all_odd_or_all_even_at_every_point
    (F : V3 → Num4) :
    (∃ FF : FamilyField, (∀ p, ∀ c ∈ FF p, held c.1 ∧ held c.2) ∧ ∀ p, F p = numT (tallyOf (FF p))) ↔
      ∀ p, (2 : ℤ) ∣ (F p).r - (F p).x ∧ (2 : ℤ) ∣ (F p).r - (F p).y ∧ (2 : ℤ) ∣ (F p).r - (F p).z := by
  constructor
  · rintro ⟨FF, _, hF⟩ p
    exact (on_the_ring_a_four_part_whole_number_is_the_number_of_some_family_exactly_when_its_parts_are_all_odd_or_all_even
      (F p)).1 ⟨FF p, (hF p).symm⟩
  · intro h
    have ex : ∀ p, ∃ fam : Family, (∀ c ∈ fam, held c.1 ∧ held c.2) ∧ F p = numT (tallyOf fam) := by
      intro p
      obtain ⟨fam, hq⟩ :=
        (on_the_ring_a_four_part_whole_number_is_the_number_of_some_family_exactly_when_its_parts_are_all_odd_or_all_even
          (F p)).2 (h p)
      obtain ⟨fam', _, hset, ht⟩ := every_family_on_the_ring_has_a_family_of_held_rings_as_long_with_the_same_tally fam
      exact ⟨fam', hset, by rw [ht, hq]⟩
    choose FF hFF using ex
    exact ⟨FF, fun p => (hFF p).1, fun p => (hFF p).2⟩

/-- **12. A field of numbers is in step with some field of one context of held rings at each point exactly
when, at every point, each of its four parts is one or minus one.** -/
theorem a_field_of_numbers_is_in_step_with_some_field_of_one_context_of_held_rings_at_each_point_exactly_when_every_part_is_one_or_minus_one
    (F : V3 → Num4) :
    (∃ m : V3 → Ctx2, (∀ p, held (m p).1 ∧ held (m p).2) ∧ ∀ p, F p = numT (waysOf (m p))) ↔
      ∀ p, ((F p).r = 1 ∨ (F p).r = -1) ∧ ((F p).x = 1 ∨ (F p).x = -1) ∧
        ((F p).y = 1 ∨ (F p).y = -1) ∧ ((F p).z = 1 ∨ (F p).z = -1) := by
  have hsg : ∀ b : Bool, signZ b = 1 ∨ signZ b = -1 := by
    intro b
    cases b <;> simp [signZ]
  constructor
  · rintro ⟨m, _, hF⟩ p
    rw [hF p, the_number_of_one_context_of_two_rings_is_the_signs_of_its_four_outputs]
    exact ⟨hsg _, hsg _, hsg _, hsg _⟩
  · intro h
    obtain ⟨s, hs⟩ := every_pair_of_outputs_is_held_by_some_held_ring
    have sg : ∀ t : ℤ, (t = 1 ∨ t = -1) → signZ (decide (t = -1)) = t := by
      intro t ht
      rcases ht with rfl | rfl <;> simp [signZ]
    refine ⟨fun p => (s (decide ((F p).r = -1)) (decide ((F p).x = -1)),
      s (decide ((F p).y = -1)) (decide ((F p).z = -1))), fun p => ⟨(hs _ _).1, (hs _ _).1⟩, fun p => ?_⟩
    obtain ⟨hr, hx, hy, hz⟩ := h p
    rw [the_number_of_one_context_of_two_rings_is_the_signs_of_its_four_outputs]
    ext
    · show (F p).r = signZ ((s (decide ((F p).r = -1)) (decide ((F p).x = -1))).2 3)
      rw [(hs _ _).2.1, sg _ hr]
    · show (F p).x = signZ ((s (decide ((F p).r = -1)) (decide ((F p).x = -1))).2 7)
      rw [(hs _ _).2.2, sg _ hx]
    · show (F p).y = signZ ((s (decide ((F p).y = -1)) (decide ((F p).z = -1))).2 3)
      rw [(hs _ _).2.1, sg _ hy]
    · show (F p).z = signZ ((s (decide ((F p).y = -1)) (decide ((F p).z = -1))).2 7)
      rw [(hs _ _).2.2, sg _ hz]

/-- **13. A step of fields of families that is alike everywhere, works one point at a time and knocks every
ring of a family, is the knock of every ring at every point; and a reading alike everywhere, one point at a
time, that reads a family as its tally's number, reads that at every point.** -/
theorem on_the_ring_a_step_and_a_reading_of_fields_of_families_alike_everywhere_and_one_point_at_a_time_are_the_knock_of_every_ring_and_the_tallys_number_at_every_point
    (Φ : FamilyField → FamilyField) (R : FamilyField → V3 → Num4)
    (hlocΦ : ∀ (m m' : FamilyField) p, m p = m' p → Φ m p = Φ m' p)
    (hAΦ : ∀ (a : V3) (m : FamilyField) p,
      Φ (fun q => m ⟨q.x + a.x, q.y + a.y, q.z + a.z⟩) p = Φ m ⟨p.x + a.x, p.y + a.y, p.z + a.z⟩)
    (hk : ∀ fam : Family, Φ (fun _ => fam) ⟨0, 0, 0⟩ = fam.map fun c => (knock c.1, knock c.2))
    (hlocR : ∀ (m m' : FamilyField) p, m p = m' p → R m p = R m' p)
    (hAR : ∀ (a : V3) (m : FamilyField) p,
      R (fun q => m ⟨q.x + a.x, q.y + a.y, q.z + a.z⟩) p = R m ⟨p.x + a.x, p.y + a.y, p.z + a.z⟩)
    (hr : ∀ fam : Family, R (fun _ => fam) ⟨0, 0, 0⟩ = numT (tallyOf fam)) :
    (∀ (FF : FamilyField) p, Φ FF p = (FF p).map fun c => (knock c.1, knock c.2)) ∧
      ∀ (FF : FamilyField) p, R FF p = numT (tallyOf (FF p)) := by
  constructor
  · intro FF p
    rw [APFOne.TheFieldForced.a_step_or_reading_alike_everywhere_and_working_one_point_at_a_time_is_one_map_at_every_point
      Φ hlocΦ hAΦ FF p, hk]
  · intro FF p
    rw [APFOne.TheFieldForced.a_step_or_reading_alike_everywhere_and_working_one_point_at_a_time_is_one_map_at_every_point
      R hlocR hAR FF p, hr]

/-- **14. A held ring knocked twice is held, with both outputs turned over.** -/
theorem a_held_ring_knocked_twice_is_held_with_both_outputs_turned_over (z : APFPaper5.K1.SideAndRing.St)
    (hz : held z) :
    held (knock (knock z)) ∧ (knock (knock z)).2 3 = !(z.2 3) ∧ (knock (knock z)).2 7 = !(z.2 7) := by
  obtain ⟨h', e3, e7⟩ :=
    APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz
  obtain ⟨h'', f3, f7⟩ :=
    APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter (knock z) h'
  exact ⟨h'', by rw [f3, e7], by rw [f7, e3]⟩

end APFSib.OnTheRing

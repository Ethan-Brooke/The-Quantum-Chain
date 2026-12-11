/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFOne_on_the_ring_a_member_kept_record_drops_the_cross_pairs_from_the_count_two_ways_at_a_time_and_erasing_it_restores_them_so_the_record_changes_what_is_held
title: On the ring, a member-kept record drops the cross pairs from a family's count two ways at a time, and
 erasing it restores them; so the record changes what is held (D6 said of families), and with it the count sees
 the pairing that the tally does not
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The builder's PLAN of 2026-12-07 13:12, route 1, step 1b, taken by this seat on Sib's
 word (MSG 214, 13:27) and the author's of 13:44: "She answered proceed". D6 of the ledger of rulings
 (2026-11-20): "Making a record changes what is held unrecorded". Englert's inequality and the quantum eraser,
 as read in the builder's REVIEW of 10:52. Imported: the definitions of this pass; row 414's family; row 415's
 statement 4 (counts read a family on the ring only through its tally).
status: PROVED, of the definitions named. No hypothesis beyond each statement's own.
statement: in words.
 1. With no member record, the recorded family's count two ways at a time is the family's own count.
 2. With each member's own record, the cross pairs drop: the count is the sum of each member's count with
    itself.
 3. The cross pairs are not nothing: two members alike count four times one member's self-count together
    and twice it apart, and for the table that counts a way with itself that self-count is positive.
 4. So keeping each member's record changes the count two ways at a time: D6, said of families.
 5. Two families of one tally (the second rings exchanged) have one count two ways at a time for every table
    when no member record is kept, and different counts for some table when each member's record is kept.
    With the record the count sees the pairing; erasing the record, it does not.
note: Beside the chain, not under it. Statement 2 is the which-path case: members with distinct records are
 counted apart, as paths with distinct which-path records do not interfere; statement 1 is the eraser. With each
 member's record the count is a sum over members, as an incoherent mixture's is. That links route 1 to row 473's
 families at a place; by hand, not typed. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_RecordedFamilyOnTheRingEachMemberWithARecordAndItsCountTwoWaysAtATimeOverPairsWhoseRecordsAgree
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring

set_option autoImplicit false

namespace APFOne.RecordedFamily

open APFOne.FamilyOnTheRing
open APFSib.UnitWays

/-! ## 1. No member record: the family's own count -/

/-- **1.** With no member record, the recorded family's count two ways at a time is the family's own count. -/
theorem with_no_member_record_the_count_is_the_familys_own (P : UWay → UWay → ℤ) (fam : Family) :
    countTwoRec P (unrecorded fam) = countTwo P fam := by
  simp only [countTwoRec, unrecorded, countTwo, pairCount, List.map_map, Function.comp_def, if_true]

/-! ## 2. Each member's own record: the cross pairs drop -/

theorem labels_of_labelled (n : ℕ) (fam : Family) : ∀ a ∈ labelled n fam, n ≤ a.1 := by
  induction fam generalizing n with
  | nil => intro a ha; simp [labelled] at ha
  | cons c fam ih =>
    intro a ha
    simp only [labelled, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact le_refl _
    · exact Nat.le_of_succ_le (ih (n + 1) a ha)

theorem countTwoRec_cons (P : UWay → UWay → ℤ) (x : ℕ × Ctx2) (L : RecFamily)
    (hx : ∀ a ∈ L, a.1 ≠ x.1) :
    countTwoRec P (x :: L) = pairCount P x.2 x.2 + countTwoRec P L := by
  have h1 : (L.map fun b => if x.1 = b.1 then pairCount P x.2 b.2 else 0).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    simp [Ne.symm (hx b hb)]
  have h2 : (L.map fun a => (if a.1 = x.1 then pairCount P a.2 x.2 else 0) +
      (L.map fun b => if a.1 = b.1 then pairCount P a.2 b.2 else 0).sum).sum = countTwoRec P L := by
    unfold countTwoRec
    congr 1
    apply List.map_congr_left
    intro a ha
    simp [hx a ha]
  unfold countTwoRec at h2 ⊢
  simp only [List.map_cons, List.sum_cons, if_true] at h2 ⊢
  rw [h1, h2]
  ring

/-- **2.** With each member's own record, the cross pairs drop: the count is the sum of each member's count with
itself. -/
theorem with_each_members_record_the_cross_pairs_drop (P : UWay → UWay → ℤ) (n : ℕ) (fam : Family) :
    countTwoRec P (labelled n fam) = (fam.map fun c => pairCount P c c).sum := by
  induction fam generalizing n with
  | nil => simp [labelled, countTwoRec]
  | cons c fam ih =>
    have hx : ∀ a ∈ labelled (n + 1) fam, a.1 ≠ n := by
      intro a ha
      have := labels_of_labelled (n + 1) fam a ha
      omega
    simp only [labelled]
    rw [countTwoRec_cons P (n, c) (labelled (n + 1) fam) hx, ih (n + 1)]
    simp

/-! ## 3. The cross pairs are not nothing -/

/-- The table that counts a way with itself. -/
theorem pairCount_self_delta (c : Ctx2) :
    pairCount (fun v v' => if v = v' then 1 else 0) c c = ∑ v, waysOf c v * waysOf c v := by
  simp only [pairCount]
  apply Finset.sum_congr rfl
  intro v _
  simp [mul_ite, ite_mul, Finset.sum_ite_eq]

theorem pairCount_self_delta_pos (c : Ctx2) : 0 < pairCount (fun v v' => if v = v' then 1 else 0) c c := by
  rw [pairCount_self_delta]
  have hv : waysOf c (true, c.1.2 3, c.1.2 7) = 1 := by
    simp [waysOf, single]
  have hle : waysOf c (true, c.1.2 3, c.1.2 7) * waysOf c (true, c.1.2 3, c.1.2 7) ≤
      ∑ v, waysOf c v * waysOf c v :=
    Finset.single_le_sum (f := fun v => waysOf c v * waysOf c v) (fun v _ => mul_self_nonneg _)
      (Finset.mem_univ _)
  rw [hv] at hle
  linarith

/-- **3.** For the table that counts a way with itself, two members alike count four times one member's count
together, and twice it apart. -/
theorem two_members_alike_count_four_together_and_two_apart (P : UWay → UWay → ℤ) (c : Ctx2) :
    countTwo P [c, c] = 4 * pairCount P c c ∧ ([c, c].map fun c' => pairCount P c' c').sum = 2 * pairCount P c c := by
  constructor
  · simp only [countTwo, pairCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-! ## 4. D6, said of families -/

/-- **4.** Keeping each member's record changes the count two ways at a time. -/
theorem keeping_each_members_record_changes_the_count (c : Ctx2) :
    countTwoRec (fun v v' => if v = v' then 1 else 0) (labelled 0 [c, c]) ≠
      countTwoRec (fun v v' => if v = v' then 1 else 0) (unrecorded [c, c]) := by
  rw [with_each_members_record_the_cross_pairs_drop, with_no_member_record_the_count_is_the_familys_own]
  obtain ⟨h4, h2⟩ := two_members_alike_count_four_together_and_two_apart
    (fun v v' => if v = v' then 1 else 0) c
  rw [h4, h2]
  have := pairCount_self_delta_pos c
  omega

/-! ## 5. With the record the count sees the pairing -/

theorem cross_heading_aux (p1 q1 p2 q2 : Bool) :
    (∑ v : UWay, ∑ v' : UWay,
      (((if v = (true, p1, q1) then (1 : ℤ) else 0) + if v = (false, p2, q2) then 1 else 0) *
          if v.1 = true ∧ v'.1 = false ∧ v.2 = v'.2 then 1 else 0) *
        ((if v' = (true, p1, q1) then 1 else 0) + if v' = (false, p2, q2) then 1 else 0)) =
      if (p1, q1) = (p2, q2) then 1 else 0 := by
  cases p1 <;> cases q1 <;> cases p2 <;> cases q2 <;> simp [Fintype.sum_prod_type]

/-- The pairing of a member counted against the heading crossed: one where the member's two rings read alike. -/
theorem pairCount_cross_heading (c : Ctx2) :
    pairCount (fun v v' => if v.1 = true ∧ v'.1 = false ∧ v.2 = v'.2 then 1 else 0) c c =
      if (c.1.2 3, c.1.2 7) = (c.2.2 3, c.2.2 7) then 1 else 0 := by
  simp only [pairCount, waysOf, single]
  exact cross_heading_aux _ _ _ _

/-- **5.** Two families of one tally, the second rings exchanged: one count two ways at a time for every
table with no member record kept; different counts for some table with each member's record kept. -/
theorem with_the_record_the_count_sees_the_pairing :
    ∃ F G : Family, tallyOf F = tallyOf G ∧
      (∀ P : UWay → UWay → ℤ, countTwoRec P (unrecorded F) = countTwoRec P (unrecorded G)) ∧
      ∃ P : UWay → UWay → ℤ, countTwoRec P (labelled 0 F) ≠ countTwoRec P (labelled 0 G) := by
  let a : APFPaper5.K1.SideAndRing.St := (false, ![false, false, true, false, true, false, false, true])
  let b : APFPaper5.K1.SideAndRing.St := (false, ![true, false, false, true, false, false, true, false])
  have ht : tallyOf [(a, a), (b, b)] = tallyOf [(a, b), (b, a)] := by
    funext v
    simp only [tallyOf, waysOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Pi.add_apply,
      Pi.zero_apply]
    ring
  refine ⟨[(a, a), (b, b)], [(a, b), (b, a)], ht, ?_, ?_⟩
  · intro P
    rw [with_no_member_record_the_count_is_the_familys_own, with_no_member_record_the_count_is_the_familys_own,
      (APFOne.TheFamilyOnTheRing.counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P 0 _).2,
      (APFOne.TheFamilyOnTheRing.counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P 0 _).2, ht]
  · refine ⟨fun v v' => if v.1 = true ∧ v'.1 = false ∧ v.2 = v'.2 then 1 else 0, ?_⟩
    rw [with_each_members_record_the_cross_pairs_drop, with_each_members_record_the_cross_pairs_drop]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pairCount_cross_heading]
    decide

end APFOne.RecordedFamily

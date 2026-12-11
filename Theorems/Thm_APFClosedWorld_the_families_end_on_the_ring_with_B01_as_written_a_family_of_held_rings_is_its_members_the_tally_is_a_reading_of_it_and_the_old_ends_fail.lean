/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFClosedWorld_the_families_end_on_the_ring_with_B01_as_written_a_family_of_held_rings_is_its_members_the_tally_is_a_reading_of_it_and_the_old_ends_fail
title: The families end on the ring with B01 as written, as a candidate: the held object is its members' pairs,
 and on held rings its members; the tally and the number are readings of it; the old ends of one tally and one
 number fail; and the tally's sum and the field's end hold as before, here proved apart from the old end's file
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. B01, as worded in FOUNDATION_INPUTS: "A physical object is its admissible continuation
 profile. Physical facts are fixed by that structure." Call 48 (this seat's NOTE of pass 439): reading (b), B01
 as written, at the families end. The author to this seat, 2026-12-07 10:21 Pacific: "im leaning twards b -
 lets explore what that would do for us if we adopted it". A direction; not a ruling. Rulings named, by the
 records on file: call 26 (record 120), every ring at a place is held; call 8 (record 109), the grid's number
 at a point is the family's number, for the field's end only. Imported: the definitions of this pass; K1's
 settled states (Thm_APFPaper5_K1_a_settled_state...); Sib's field of families, its statement on the knocked
 tally's number. Row 414's family. Row 470, on the family at a point, is the same candidate in another world.
status: PROVED, of the definitions named, from the named hypotheses of each statement. A CANDIDATE: nothing
 here replaces the chain's ends; that is the author's.
statement: in words.
 1. A held ring knocked is held, and its two outputs turn as the knock on a pair turns them. So a held ring
    along any future of rests and knocks stays held and reads as its pair's trajectory (row 466's).
 2. At step nought a family's continuation reading is its members' pairs now.
 3. For families of held rings: two families have one continuation profile exactly when their members' pairs
    agree as a collection.
 4. On held rings a context is fixed by its two pairs. So for families of held rings the members' pairs are the
    members: what one continuation profile identifies is a family's contexts, in some order.
 5. The tally is a reading of the object: families with one continuation profile have one tally, and so one
    number.
 6. The candidate end: for any reading of the object that keeps B01 as written, a family of held rings is one
    object with another exactly when their members' pairs agree as a collection.
 7. Two families of held rings with their second rings exchanged hold one tally and have two continuation
    profiles. So under B01 as written, the old end of one tally (two families of one tally are one) is false,
    and so is the old end of one number.
 8. The tally's number is the sum of its members' numbers (the old file's statement 6, proved again here).
 9. The field's end (the old file's statement 8, proved again here): with every ring held and a field of
    numbers in step with a field of families, the field stays in step when the grid turns and every ring is
    knocked.
 10. The candidate, bundled.
note: Statements 8 and 9 are proved again so that the candidate ends need nothing of the old end's theorem
 file, whose notes name call 6, call 7, call 11 and record 104 with calls 2 and 3. Their statements are the old
 ones word for word. Statement 4 makes plain what reading (b) as typed does: it identifies nothing but the order
 of the members. The reading of a family's continuation member by member is part of (b) as typed (see the
 definition file). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFClosedWorld_ContinuationEndOnTheRingAFamilyOfRingsReadRingByRingAtMarks3And7AlongACommonFutureOfRestsAndKnocksAndB01ReadAsWritten
import Definitions.Def_APFClosedWorld_APlaceThatRestsOrKnocksItsFuturesAsSchedulesAndItsCommittedRecordsAsMarksThatStayDrawnThroughARest
import Theorems.Thm_APFPaper5_K1_a_settled_state_of_Spencer_Browns_modulator_is_fixed_by_its_two_outputs_and_on_Sibs_tallies_what_the_number_does_not_see_is_ways_tallied_with_their_reverses
import Theorems.Thm_APFSib_a_field_of_families_the_field_of_marks_is_its_case_of_one_member_at_each_point_row_372s_end_holds_for_it_and_which_fields_of_numbers_are_in_step_with_one

set_option autoImplicit false

namespace APFClosedWorld.ContinuationEndOnTheRing

open APFOne.FamilyOnTheRing
open APFSib.UnitWays
open APFPaper5.K1.SideAndRing (held knock)
open LawsOfForm

/-! ## 1. A held ring along a future -/

/-- **1.** A held ring knocked is held, and its two outputs turn as the knock on a pair turns them. -/
theorem a_held_ring_knocked_is_held_and_reads_as_its_pair_knocked (z : APFPaper5.K1.SideAndRing.St)
    (hz : held z) :
    held (knock z) ∧ pairOf (knock z) = APFPaper5.K2.RunOfKnocks.knock (pairOf z) := by
  obtain ⟨a, s⟩ := z
  have hs : eightStep a s = s := hz
  rcases APFPaper5.K1.SettledByTwoOutputs.a_settled_state_is_one_of_four a s hs with
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    refine ⟨?_, rfl⟩ <;> show eightStep _ _ = _ <;> funext i <;> fin_cases i <;> rfl

/-- **1, along a future.** A held ring stays held along any future of rests and knocks, and reads as its pair's
trajectory. -/
theorem a_held_ring_along_a_future_reads_as_its_pairs_trajectory (σ : Nat → Bool)
    (z : APFPaper5.K1.SideAndRing.St) (hz : held z) (t : Nat) :
    held (ringTraj σ z t) ∧ pairOf (ringTraj σ z t) = APFClosedWorld.RestOrKnock.traj σ (pairOf z) t := by
  induction t with
  | zero => exact ⟨hz, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [ringTraj, APFClosedWorld.RestOrKnock.traj, APFClosedWorld.RestOrKnock.stepBy]
    cases hσ : σ t
    · exact ⟨h1, h2⟩
    · rw [if_pos rfl, if_pos rfl]
      obtain ⟨k1, k2⟩ := a_held_ring_knocked_is_held_and_reads_as_its_pair_knocked _ h1
      exact ⟨k1, by rw [k2, h2]⟩

/-! ## 2 and 3. The continuation profile and the members' pairs -/

/-- **2.** At step nought a family's continuation reading is its members' pairs now. -/
theorem famReadingRing_zero (fam : Family) (σ : Nat → Bool) : famReadingRing fam σ 0 = ringPairs fam := rfl

/-- For a family of held rings, its continuation reading is its members' pairs carried along the future. -/
theorem famReadingRing_of_held (fam : Family) (hs : ∀ c ∈ fam, held c.1 ∧ held c.2) (σ : Nat → Bool)
    (t : Nat) :
    famReadingRing fam σ t = (ringPairs fam).map fun q =>
      (APFClosedWorld.RestOrKnock.traj σ q.1 t, APFClosedWorld.RestOrKnock.traj σ q.2 t) := by
  simp only [famReadingRing, ringPairs, List.map_map]
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp_apply]
  rw [(a_held_ring_along_a_future_reads_as_its_pairs_trajectory σ c.1 (hs c hc).1 t).2,
    (a_held_ring_along_a_future_reads_as_its_pairs_trajectory σ c.2 (hs c hc).2 t).2]

/-- **3.** For families of held rings: one continuation profile exactly when the members' pairs agree as a
collection. -/
theorem sameContinuationRing_iff (fam fam' : Family) (hs : ∀ c ∈ fam, held c.1 ∧ held c.2)
    (hs' : ∀ c ∈ fam', held c.1 ∧ held c.2) :
    SameContinuationRing fam fam' ↔ (ringPairs fam).Perm (ringPairs fam') := by
  constructor
  · intro h
    exact h (fun _ => false) 0
  · intro h σ t
    rw [famReadingRing_of_held fam hs σ t, famReadingRing_of_held fam' hs' σ t]
    exact h.map _

/-! ## 4. On held rings the pairs are the members -/

/-- **4.** On held rings a context is fixed by its two pairs. -/
theorem on_held_rings_a_context_is_fixed_by_its_two_pairs (c c' : Ctx2) (h1 : held c.1) (h2 : held c.2)
    (h1' : held c'.1) (h2' : held c'.2) (e : (pairOf c.1, pairOf c.2) = (pairOf c'.1, pairOf c'.2)) :
    c = c' := by
  obtain ⟨⟨a, s⟩, ⟨b, u⟩⟩ := c
  obtain ⟨⟨a', s'⟩, ⟨b', u'⟩⟩ := c'
  simp only [pairOf, Prod.mk.injEq] at e
  obtain ⟨⟨e13, e17⟩, ⟨e23, e27⟩⟩ := e
  obtain ⟨x1, x2⟩ := APFPaper5.K1.SettledByTwoOutputs.a_settled_state_and_its_input_are_fixed_by_its_two_outputs
    a a' s s' h1 h1' e13 e17
  obtain ⟨y1, y2⟩ := APFPaper5.K1.SettledByTwoOutputs.a_settled_state_and_its_input_are_fixed_by_its_two_outputs
    b b' u u' h2 h2' e23 e27
  subst x1 x2 y1 y2
  rfl

/-! ## 5. The tally is a reading of the object -/

/-- The ways a context holds, read off its two pairs. -/
theorem waysOf_eq_of_pairs (c : Ctx2) :
    waysOf c = single (true, (pairOf c.1).1, (pairOf c.1).2) + single (false, (pairOf c.2).1, (pairOf c.2).2) :=
  rfl

/-- A family's tally, read off its members' pairs. -/
theorem tallyOf_eq_sum_over_ringPairs (fam : Family) :
    tallyOf fam = ((ringPairs fam).map fun q => single (true, q.1.1, q.1.2) + single (false, q.2.1, q.2.2)).sum := by
  simp only [tallyOf, ringPairs, List.map_map]
  rfl

/-- **5.** Families with one continuation profile have one tally, and so one number. -/
theorem one_continuation_profile_one_tally (fam fam' : Family) (h : SameContinuationRing fam fam') :
    tallyOf fam = tallyOf fam' ∧ numT (tallyOf fam) = numT (tallyOf fam') := by
  have hp : (ringPairs fam).Perm (ringPairs fam') := h (fun _ => false) 0
  have ht : tallyOf fam = tallyOf fam' := by
    rw [tallyOf_eq_sum_over_ringPairs, tallyOf_eq_sum_over_ringPairs]
    exact (hp.map _).sum_eq
  exact ⟨ht, by rw [ht]⟩

/-! ## 6. The candidate end -/

/-- **6. The candidate end on the ring**: for any reading of the object that keeps B01 as written, a family of held
rings is one object with another exactly when their members' pairs agree as a collection. -/
theorem under_B01_as_written_a_family_of_held_rings_is_its_members_pairs {O : Type} (obj : Family → O)
    (hB01 : ∀ fam fam', obj fam = obj fam' ↔ SameContinuationRing fam fam') (fam fam' : Family)
    (hs : ∀ c ∈ fam, held c.1 ∧ held c.2) (hs' : ∀ c ∈ fam', held c.1 ∧ held c.2) :
    obj fam = obj fam' ↔ (ringPairs fam).Perm (ringPairs fam') :=
  (hB01 fam fam').trans (sameContinuationRing_iff fam fam' hs hs')

/-! ## 7. The old ends fail -/

/-- A held ring whose outputs read (false, true). -/
theorem held_first : held (false, ![false, false, true, false, true, false, false, true]) := by
  show eightStep _ _ = _
  funext i; fin_cases i <;> rfl

/-- A held ring whose outputs read (true, false). -/
theorem held_second : held (false, ![true, false, false, true, false, false, true, false]) := by
  show eightStep _ _ = _
  funext i; fin_cases i <;> rfl

/-- **7.** Two families of held rings with their second rings exchanged hold one tally and have two continuation
profiles. -/
theorem two_families_of_held_rings_of_one_tally_have_two_continuation_profiles :
    ∃ fam fam' : Family, (∀ c ∈ fam, held c.1 ∧ held c.2) ∧ (∀ c ∈ fam', held c.1 ∧ held c.2) ∧
      tallyOf fam = tallyOf fam' ∧ ¬ SameContinuationRing fam fam' := by
  let a : APFPaper5.K1.SideAndRing.St := (false, ![false, false, true, false, true, false, false, true])
  let b : APFPaper5.K1.SideAndRing.St := (false, ![true, false, false, true, false, false, true, false])
  have ha : held a := held_first
  have hb : held b := held_second
  refine ⟨[(a, a), (b, b)], [(a, b), (b, a)], ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨ha, ha⟩
    · exact ⟨hb, hb⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨ha, hb⟩
    · exact ⟨hb, ha⟩
  · funext v
    simp only [tallyOf, waysOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Pi.add_apply,
      Pi.zero_apply]
    ring
  · intro h
    have hp : (ringPairs [(a, a), (b, b)]).Perm (ringPairs [(a, b), (b, a)]) := h (fun _ => false) 0
    revert hp
    decide

/-- **7, said of the old ends.** Under B01 as written, neither "two families of one tally are one" nor "two
families of one number are one" holds of families of held rings. -/
theorem under_B01_as_written_the_old_ends_of_one_tally_and_one_number_fail {O : Type} (obj : Family → O)
    (hB01 : ∀ fam fam', obj fam = obj fam' ↔ SameContinuationRing fam fam') :
    (¬ ∀ fam fam' : Family, (∀ c ∈ fam, held c.1 ∧ held c.2) → (∀ c ∈ fam', held c.1 ∧ held c.2) →
        tallyOf fam = tallyOf fam' → obj fam = obj fam') ∧
      (¬ ∀ fam fam' : Family, (∀ c ∈ fam, held c.1 ∧ held c.2) → (∀ c ∈ fam', held c.1 ∧ held c.2) →
        numT (tallyOf fam) = numT (tallyOf fam') → obj fam = obj fam') := by
  obtain ⟨fam, fam', hs, hs', ht, hne⟩ := two_families_of_held_rings_of_one_tally_have_two_continuation_profiles
  exact ⟨fun hend => hne ((hB01 fam fam').1 (hend fam fam' hs hs' ht)),
    fun hend => hne ((hB01 fam fam').1 (hend fam fam' hs hs' (by rw [ht])))⟩

/-! ## 8 and 9. The tally's sum and the field's end, proved apart from the old end's file -/

/-- **8.** The tally's number is the sum of its members' numbers. -/
theorem the_tallys_number_is_the_sum_of_its_members_numbers (fam : Family) :
    (numT (tallyOf fam)).r = (fam.map fun c => (numT (waysOf c)).r).sum ∧
      (numT (tallyOf fam)).x = (fam.map fun c => (numT (waysOf c)).x).sum ∧
      (numT (tallyOf fam)).y = (fam.map fun c => (numT (waysOf c)).y).sum ∧
      (numT (tallyOf fam)).z = (fam.map fun c => (numT (waysOf c)).z).sum := by
  have hadd : ∀ n m : Tally, (numT (n + m)).r = (numT n).r + (numT m).r ∧
      (numT (n + m)).x = (numT n).x + (numT m).x ∧ (numT (n + m)).y = (numT n).y + (numT m).y ∧
      (numT (n + m)).z = (numT n).z + (numT m).z := by
    intro n m
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [numT, add_mul, Finset.sum_add_distrib]
  induction fam with
  | nil => simp [tallyOf, numT]
  | cons c fam ih =>
    have e : tallyOf (c :: fam) = waysOf c + tallyOf fam := by simp [tallyOf]
    obtain ⟨h1, h2, h3, h4⟩ := hadd (waysOf c) (tallyOf fam)
    obtain ⟨i1, i2, i3, i4⟩ := ih
    simp only [List.map_cons, List.sum_cons, e]
    exact ⟨h1.trans (by rw [i1]), h2.trans (by rw [i2]), h3.trans (by rw [i3]), h4.trans (by rw [i4])⟩

/-- The ways of a context of two held rings, both knocked, are its ways knocked. -/
theorem ways_of_two_held_rings_knocked (c : Ctx2) (h1 : held c.1) (h2 : held c.2) :
    waysOf (knock c.1, knock c.2) = knockT (waysOf c) := by
  have k1 := (a_held_ring_knocked_is_held_and_reads_as_its_pair_knocked c.1 h1).2
  have k2 := (a_held_ring_knocked_is_held_and_reads_as_its_pair_knocked c.2 h2).2
  simp only [pairOf, APFPaper5.K2.RunOfKnocks.knock, Prod.mk.injEq] at k1 k2
  funext v
  simp only [waysOf, knockT, k1.1, k1.2, k2.1, k2.2, single]
  obtain ⟨b, x, y⟩ := v
  generalize c.1.2 3 = p1; generalize c.1.2 7 = q1; generalize c.2.2 3 = p2; generalize c.2.2 7 = q2
  cases b <;> cases x <;> cases y <;> cases p1 <;> cases q1 <;> cases p2 <;> cases q2 <;> rfl

/-- The tally of a family of held rings, all knocked, is its tally knocked. -/
theorem tally_of_held_rings_all_knocked (fam : Family) (hs : ∀ c ∈ fam, held c.1 ∧ held c.2) :
    tallyOf (fam.map fun c => (knock c.1, knock c.2)) = knockT (tallyOf fam) := by
  induction fam with
  | nil => funext v; simp [tallyOf, knockT]
  | cons c fam ih =>
    have hc := hs c (List.mem_cons_self ..)
    have hrest : ∀ d ∈ fam, held d.1 ∧ held d.2 := fun d hd => hs d (List.mem_cons_of_mem _ hd)
    have e1 : tallyOf ((c :: fam).map fun c => (knock c.1, knock c.2)) =
        waysOf (knock c.1, knock c.2) + tallyOf (fam.map fun c => (knock c.1, knock c.2)) := by
      simp [tallyOf]
    have e2 : tallyOf (c :: fam) = waysOf c + tallyOf fam := by simp [tallyOf]
    rw [e1, e2, ih hrest, ways_of_two_held_rings_knocked c hc.1 hc.2]
    funext v; simp [knockT]

/-- **9. The field's end**, as before: with every ring held and a field of numbers in step with a field of
families, the field stays in step when the grid turns and every ring is knocked. -/
theorem the_fields_end_a_field_in_step_with_a_field_of_families_of_held_rings_stays_in_step_when_every_ring_is_knocked
    (F : APFPaper6.TurnRule3.V3 → APFPaper6.TurnRule3.Num4) (FF : FamilyField)
    (hs : ∀ p, ∀ c ∈ FF p, held c.1 ∧ held c.2) (hF : ∀ p, F p = numT (tallyOf (FF p))) :
    ∀ p, APFPaper6.TurnRule3.turnInPlace ⟨0, 1, 0, 0⟩ (F p) =
      numT (tallyOf ((FF p).map fun c => (knock c.1, knock c.2))) := by
  intro p
  rw [tally_of_held_rings_all_knocked (FF p) (hs p),
    APFSib.AFieldOfFamilies.the_number_of_a_knocked_tally_is_the_turn_in_place_by_the_unit_of_its_number, hF p]

/-! ## 10. The candidate, bundled -/

/-- **10. The families end on the ring with B01 as written**: (6) a family of held rings is its members' pairs,
as a collection; (4) on held rings those pairs fix the contexts; (5) the tally and the number are readings of
the object; and (7) the old ends of one tally and of one number fail. -/
theorem the_families_end_on_the_ring_restated_with_B01_as_written {O : Type} (obj : Family → O)
    (hB01 : ∀ fam fam', obj fam = obj fam' ↔ SameContinuationRing fam fam') :
    (∀ fam fam' : Family, (∀ c ∈ fam, held c.1 ∧ held c.2) → (∀ c ∈ fam', held c.1 ∧ held c.2) →
      (obj fam = obj fam' ↔ (ringPairs fam).Perm (ringPairs fam'))) ∧
    (∀ c c' : Ctx2, held c.1 → held c.2 → held c'.1 → held c'.2 →
      (pairOf c.1, pairOf c.2) = (pairOf c'.1, pairOf c'.2) → c = c') ∧
    (∀ fam fam' : Family, obj fam = obj fam' → numT (tallyOf fam) = numT (tallyOf fam')) ∧
    (¬ ∀ fam fam' : Family, (∀ c ∈ fam, held c.1 ∧ held c.2) → (∀ c ∈ fam', held c.1 ∧ held c.2) →
        numT (tallyOf fam) = numT (tallyOf fam') → obj fam = obj fam') :=
  ⟨fun fam fam' hs hs' => under_B01_as_written_a_family_of_held_rings_is_its_members_pairs obj hB01 fam fam' hs hs',
    on_held_rings_a_context_is_fixed_by_its_two_pairs,
    fun fam fam' h => (one_continuation_profile_one_tally fam fam' ((hB01 fam fam').1 h)).2,
    (under_B01_as_written_the_old_ends_of_one_tally_and_one_number_fail obj hB01).2⟩

end APFClosedWorld.ContinuationEndOnTheRing

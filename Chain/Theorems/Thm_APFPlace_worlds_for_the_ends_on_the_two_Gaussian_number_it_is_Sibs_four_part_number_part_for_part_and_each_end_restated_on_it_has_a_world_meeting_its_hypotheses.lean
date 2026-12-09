/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFPlace_worlds_for_the_ends_on_the_two_Gaussian_number_it_is_Sibs_four_part_number_part_for_part_and_each_end_restated_on_it_has_a_world_meeting_its_hypotheses
title: Worlds for the ends on the two-Gaussian number: it is Sib's four-part number part for part, and each end restated
 on it has a world meeting its hypotheses
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 08:33 Pacific: "Let's get started while we wait for the
 sink" (read: the sync). The candidate tree's Models/D, carried to the master tree. Imported: row 522 (the ends on
 the two-Gaussian number); row 519 (Sib's number in four parts, numT_r to numT_z); Sib's companion of the six ends
 (for each end a world meets all its hypotheses); row 436's companion (the circle's world).
status: PROVED.
statement: in words.
 1. Part for part, the two-Gaussian number is Sib's four-part number numT.
 (A helper: a part of the number is a sum over the ways with that part's weight.)
 2. A world meets K3's end at a place on the two-Gaussian number, call 3 in its own form, with the objects the numbers.
 3. A world meets the field's end on the place's own number: every ring held, every place's number not nought.
 4. A world meets the circle's end on the two-Gaussian number.
note: So none of row 522's ends is empty, and statement 1 shows they say of the same four whole numbers what the ends
 on numT said. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPlace_the_ends_on_the_two_Gaussian_number_the_members_sum_the_end_at_a_place_the_field_turned_by_i_on_each_heading_said_of_the_places_own_number_and_the_circle
import Theorems.Thm_APFOne_for_each_end_a_world_meets_all_its_hypotheses_together_the_grid_the_tallies_the_numbers_and_a_field_of_held_rings_so_no_end_is_empty
import Theorems.Thm_APFPaper5_the_circle_on_the_chain_where_a_link_carries_three_held_ways_the_turns_runs_carry_come_near_every_point_of_the_circle_each_ruling_needed_and_all_met_together

set_option autoImplicit false

namespace APFPlace.TwoGaussianWorlds

open APFPlace.TwoGaussian APFPlace.TwoGaussianEnds APFOriented APFSib.UnitWays APFOne.FamilyOnTheRing

/-- **1. Part for part, the two-Gaussian number is Sib's four-part number.** -/
theorem the_two_gaussian_number_is_the_four_part_number (t : Tally) :
    (numG t).1 = ⟨(numT t).r, (numT t).x⟩ ∧ (numG t).2 = ⟨(numT t).y, (numT t).z⟩ := by
  obtain ⟨a1, a2, a3, a4⟩ := numG_parts t
  refine ⟨Zsqrtd.ext ?_ ?_, Zsqrtd.ext ?_ ?_⟩
  · rw [a1, APFOriented.Records.numT_r]
  · rw [a2, APFOriented.Records.numT_x]
  · rw [a3, APFOriented.Records.numT_y]
  · rw [a4, APFOriented.Records.numT_z]

/-- The weight a part of the number gives a way: part 0 and 1 on the first heading, 2 and 3 on the second. -/
theorem part_sum (t : Tally) (i : Fin 4) :
    (∑ w : UWay, t w * (if i = 0 then (if w.1 then APFMark.Inside.signZ w.2.1 else 0)
      else if i = 1 then (if w.1 then APFMark.Inside.signZ w.2.2 else 0)
      else if i = 2 then (if w.1 then 0 else APFMark.Inside.signZ w.2.1)
      else (if w.1 then 0 else APFMark.Inside.signZ w.2.2))) =
    (if i = 0 then (numG t).1.re else if i = 1 then (numG t).1.im else if i = 2 then (numG t).2.re else (numG t).2.im) := by
  obtain ⟨a1, a2, a3, a4⟩ := numG_parts t
  fin_cases i <;> simp [Fintype.sum_prod_type, APFMark.Inside.signZ, a1, a2, a3, a4] <;> ring


/-- **2. A world meets K3's end at a place on the two-Gaussian number (statement 6 of row 522), with call 3 in its own
form and the objects the numbers.** Each record reads one part of a family's number: a count one way at a time by a
table that is a part's weight against a way and its reverse, which the reverse of either way turns over. -/
theorem a_world_meets_the_end_at_a_place_on_the_two_gaussian_number :
    ∃ (obj : Family → GaussianInt × GaussianInt) (ρ : Fin 4 × ℤ → GaussianInt × GaussianInt → Bool),
      (∀ o o', (∀ k, ρ k o = ρ k o') → o = o') ∧
      (∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
        (∀ w v, P (oppU w) v = -P w v) ∧ (∀ w v, P v (oppU w) = -P v w) ∧
        ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam)) ∧
      ∀ fam fam', obj fam = obj fam' ↔ numG (tallyOf fam) = numG (tallyOf fam') := by
  let comp : Fin 4 → GaussianInt × GaussianInt → ℤ := fun i o =>
    if i = 0 then o.1.re else if i = 1 then o.1.im else if i = 2 then o.2.re else o.2.im
  let a : Fin 4 → UWay → ℤ := fun i w =>
    if i = 0 then (if w.1 then APFMark.Inside.signZ w.2.1 else 0)
    else if i = 1 then (if w.1 then APFMark.Inside.signZ w.2.2 else 0)
    else if i = 2 then (if w.1 then 0 else APFMark.Inside.signZ w.2.1)
    else (if w.1 then 0 else APFMark.Inside.signZ w.2.2)
  let v0 : UWay := (true, false, false)
  let b : UWay → ℤ := fun v => (if v = v0 then 1 else 0) - (if v = oppU v0 then 1 else 0)
  have ha : ∀ i w, a i (oppU w) = -a i w := by
    intro i w; obtain ⟨x, y, z⟩ := w
    fin_cases i <;> cases x <;> cases y <;> cases z <;> simp [a, oppU, APFMark.Inside.signZ]
  have hb : ∀ w, b (oppU w) = -b w := by
    intro w; obtain ⟨x, y, z⟩ := w
    cases x <;> cases y <;> cases z <;> simp [b, v0, oppU]
  have hsum : ∀ (t : Tally) (i : Fin 4), (∑ v, ∑ v', t v * (a i v * b v') * single v0 v') = comp i (numG t) := by
    intro t i
    have inner : ∀ v, (∑ v', t v * (a i v * b v') * single v0 v') = t v * a i v := by
      intro v
      rw [Finset.sum_eq_single v0]
      · simp [b, single, v0, oppU]
      · intro v' _ hv'; simp [single, hv']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [inner]
    exact part_sum t i
  refine ⟨fun fam => numG (tallyOf fam), fun k o => decide (comp k.1 o = k.2), ?_, ?_, fun _ _ => Iff.rfl⟩
  · intro o o' h
    have e : ∀ i : Fin 4, comp i o = comp i o' := fun i => by
      have := h (i, comp i o)
      simp only [decide_true, eq_comm (a := true), decide_eq_true_eq] at this
      exact this.symm
    refine Prod.ext (Zsqrtd.ext ?_ ?_) (Zsqrtd.ext ?_ ?_)
    · simpa [comp] using e 0
    · simpa [comp] using e 1
    · simpa [comp] using e 2
    · simpa [comp] using e 3
  · intro k
    refine ⟨fun v v' => a k.1 v * b v', single v0, fun x _ => decide (x = k.2), fun w v => ?_, fun w v => ?_,
      fun fam => ?_⟩
    · simp only [ha]; ring
    · simp only [hb]; ring
    · rw [(APFOne.TheFamilyOnTheRing.counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally
        _ _ fam).1, hsum]

/-- **3. A world meets the field's end on the place's own number (statement 10 of row 522): every ring held, and every
place's number not nought.** -/
theorem a_world_meets_the_fields_end_on_the_places_own_number :
    ∃ FF : APFPaper6.TurnRule3.V3 → Family,
      (∀ p, ∀ c ∈ FF p, APFPaper5.K1.SideAndRing.held c.1 ∧ APFPaper5.K1.SideAndRing.held c.2) ∧
      ∀ p, numG (tallyOf (FF p)) ≠ 0 := by
  obtain ⟨F, FF, hs, hF, hne⟩ := APFOne.WorldsAtTheEnds.a_world_meets_the_fields_end_with_every_ring_held_and_a_field_not_nought
  refine ⟨FF, hs, fun p h0 => hne p ?_⟩
  obtain ⟨e1, e2⟩ := the_two_gaussian_number_is_the_four_part_number (tallyOf (FF p))
  have z1 : (numG (tallyOf (FF p))).1 = 0 := by rw [h0]; rfl
  have z2 : (numG (tallyOf (FF p))).2 = 0 := by rw [h0]; rfl
  rw [e1] at z1; rw [e2] at z2
  rw [hF p]
  have r1 := congrArg Zsqrtd.re z1; have i1 := congrArg Zsqrtd.im z1
  have r2 := congrArg Zsqrtd.re z2; have i2 := congrArg Zsqrtd.im z2
  simp at r1 i1 r2 i2
  exact APFPaper6.TurnRule3.Num4.ext r1 i1 r2 i2

/-- **4. A world meets the circle's end on the two-Gaussian number (statement 12 of row 522).** -/
theorem a_world_meets_the_circles_end_on_the_two_gaussian_number :
    ∃ (num : List (Unit × Bool) → GaussianInt) (turn : List (Unit × Bool) → Circle),
      num [] = 1 ∧ (∀ h w, num (h :: w) = num [h] * num w) ∧
      (∀ l, num [(l, false)] = star (num [(l, true)])) ∧
      num [((), true)] = (numG (fun v => 2 * single (true, false, false) v + single (true, true, false) v)).1 ∧
      (∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) := by
  obtain ⟨num, turn, h1, h2, h3, h4, h5⟩ :=
    APFPaper5.TheCircleOnTheChain.a_world_meets_every_hypothesis_of_the_circles_end_together
  refine ⟨num, turn, h1, h2, h3, ?_, h5⟩
  rw [h4, (the_two_gaussian_number_is_the_four_part_number _).1]

end APFPlace.TwoGaussianWorlds

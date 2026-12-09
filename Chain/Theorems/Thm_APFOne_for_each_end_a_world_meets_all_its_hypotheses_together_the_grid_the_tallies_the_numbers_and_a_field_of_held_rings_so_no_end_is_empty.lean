/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFOne_for_each_end_a_world_meets_all_its_hypotheses_together_the_grid_the_tallies_the_numbers_and_a_field_of_held_rings_so_no_end_is_empty
title: For each end, a world meets all its hypotheses together: the grid, the tallies, the numbers, and a field
 of held rings. So no end is empty
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 17:35 Pacific: "proceed". A direction; not a
 ruling. It answers this seat's reply of about 17:00, which named this as next. Row 429 (pass 410) shows each
 hypothesis of the six ends is needed; it left open whether the hypotheses of each end hold together. The six
 ends are those of BASIS version 16. Used: row 371, statement 4 (every whole point is the count of some run);
 row 415, statement 4 (counts read a family only through its tally); K3's statement 5 (the overlap is kept by
 the knock).
status: PROVED. No definition is added. Every world is written out in its statement.
statement: in words.
 1. The grid of any number of axes meets every hypothesis of the grid's end together: B01, ruling A, call 4,
    call 5, and that no run with a count other than nought comes back.
 2. A world meets both hypotheses of the end of one tally (row 415, statement 5), with the objects the
    tallies: two families are one object exactly when they hold one tally.
 3. A world meets every hypothesis of the end of one number (row 415, statement 7), with the objects the
    numbers: each record is a count by the overlap against one way of a heading, and two families are one
    object exactly when they hold one number.
 4. A world meets both hypotheses of the field's end (row 415, statement 8), with every ring held and the
    field not nought anywhere: one context of two held rings at every point.
note: What it shows. No end is empty: its hypotheses hold together somewhere, so the end says something. In 2
 and 3 the end is also as sharp as it can be, since in that world the objects are exactly the tallies, or the
 numbers. With row 429: at each end the hypotheses are met together, and none of them follows from the rest.
 WHAT IT DOES NOT SHOW. That these are the worlds of record, or the only ones. That any hypothesis is true of
 the world. That the open condition of record 108 holds: statement 1 says only that the grid meets it. Row
 415's statement 6 and row 376's end have no hypothesis. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFPaper6_by_B01_with_ruling_A_and_a_run_of_hops_read_only_through_its_oriented_count_runs_of_one_count_reach_one_place_so_the_places_are_the_grid_up_to_its_periods
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring

set_option autoImplicit false

namespace APFOne.WorldsAtTheEnds

open APFOne.FamilyOnTheRing APFSib.UnitWays APFPaper5.K1.SideAndRing APFPaper6.TurnRule3 APFMark.Inside

/-- **1. The grid of `d` axes meets every hypothesis of the grid's end together**, the open condition of record
108 among them. -/
theorem the_grid_meets_every_hypothesis_of_the_grids_end_together (d : ℕ) :
    ∃ (hop : Fin d × Bool → (Fin d → ℤ) → (Fin d → ℤ)) (reach : List (Fin d × Bool) → (Fin d → ℤ))
      (cnt : List (Fin d × Bool) → Fin d → ℤ) (ρ : (Fin d → ℤ) → (Fin d → ℤ) → Bool) (ctx : (Fin d → ℤ) → Unit),
      reach [] = 0 ∧ (∀ h w, reach (h :: w) = hop h (reach w)) ∧ cnt [] = 0 ∧
      (∀ h w, cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w) ∧
      (∀ p, ∃ w, reach w = p) ∧
      (∀ p q, (∀ k, ρ k p = ρ k q) → p = q) ∧
      (∀ p q, ctx p = ctx q) ∧
      (∀ k, (∃ l : Unit → Bool, ∀ p, ρ k p = l (ctx p)) ∨
        ∃ f : (Fin d → ℤ) → Bool, ∀ w, ρ k (reach w) = f (cnt w)) ∧
      (∀ w, reach w = 0 → cnt w = 0) := by
  let hop : Fin d × Bool → (Fin d → ℤ) → (Fin d → ℤ) :=
    fun h p => (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + p
  let reach : List (Fin d × Bool) → (Fin d → ℤ) := fun w => w.foldr hop 0
  refine ⟨hop, reach, reach, fun k p => decide (p = k), fun _ => (), rfl, fun _ _ => rfl, rfl, fun _ _ => rfl,
    fun p => APFPaper6.GridFromRecords.every_whole_point_is_the_count_of_some_run reach rfl (fun _ _ => rfl) p,
    fun p q hpq => by simpa [eq_comm] using hpq q, fun _ _ => rfl,
    fun k => Or.inr ⟨fun c => decide (c = k), fun _ => rfl⟩, fun _ hw => hw⟩

/-- **2. A world for the end of one tally, where the objects are the tallies.** Each record reads one way's
entry, a count one way at a time; two families are one object exactly when they hold one tally. -/
theorem a_world_meets_the_end_of_one_tally_where_the_objects_are_the_tallies :
    ∃ (obj : Family → Tally) (ρ : UWay × ℤ → Tally → Bool),
      (∀ o o', (∀ k, ρ k o = ρ k o') → o = o') ∧
      (∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
        ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam)) ∧
      ∀ fam fam', obj fam = obj fam' ↔ tallyOf fam = tallyOf fam' := by
  refine ⟨tallyOf, fun k o => decide (o k.1 = k.2), fun o o' h => ?_, fun k => ?_, fun _ _ => Iff.rfl⟩
  · funext v
    simpa [eq_comm] using h (v, o' v)
  · refine ⟨fun u u' => if u = u' then 1 else 0, single k.1, fun a _ => decide (a = k.2), fun fam => ?_⟩
    rw [(APFOne.TheFamilyOnTheRing.counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally
      _ _ fam).1]
    simp [single, mul_ite, Finset.sum_ite_eq']

/-- **3. A world for the end of one number, where the objects are the numbers.** Each record is a count one way
at a time by the overlap, kept by the knock and turned over by the reverse, against one way of a heading; two
families are one object exactly when they hold one number. -/
theorem a_world_meets_the_end_of_one_number_where_the_objects_are_the_numbers :
    ∃ (obj : Family → Num4) (ρ : Fin 4 × ℤ → Num4 → Bool),
      (∀ o o', (∀ k, ρ k o = ρ k o') → o = o') ∧
      (∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
        (∀ w w', P (knockU w) (knockU w') = P w w') ∧ (∀ w w', P (oppU w) w' = -P w w') ∧
        ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam)) ∧
      ∀ fam fam', obj fam = obj fam' ↔ numT (tallyOf fam) = numT (tallyOf fam') := by
  refine ⟨fun fam => numT (tallyOf fam),
    fun k o => decide (![o.r + o.x, o.r - o.x, o.y + o.z, o.y - o.z] k.1 = k.2), fun o o' h => ?_, fun k => ?_,
    fun _ _ => Iff.rfl⟩
  · have h0 : o.r + o.x = o'.r + o'.x := of_decide_eq_true (by have := h (0, o'.r + o'.x); simp at this; exact this)
    have h1 : o.r - o.x = o'.r - o'.x := of_decide_eq_true (by have := h (1, o'.r - o'.x); simp at this; exact this)
    have h2 : o.y + o.z = o'.y + o'.z := of_decide_eq_true (by have := h (2, o'.y + o'.z); simp at this; exact this)
    have h3 : o.y - o.z = o'.y - o'.z := of_decide_eq_true (by have := h (3, o'.y - o'.z); simp at this; exact this)
    ext <;> omega
  · refine ⟨overlapU, single (![(true, false, false), (true, false, true), (false, false, false),
      (false, false, true)] k.1), fun a _ => decide (a = k.2),
      APFPaper5.K3.CountsReadOnlyTheNumber.the_overlap_meets_both_conditions.1, fun w w' => ?_, fun fam => ?_⟩
    · obtain ⟨a, b, c⟩ := w
      obtain ⟨a', b', c'⟩ := w'
      cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide
    · rw [(APFOne.TheFamilyOnTheRing.counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally
        _ _ fam).1]
      obtain ⟨j, n⟩ := k
      fin_cases j <;>
        simp [numT, numU, single, overlapU, signZ, Fintype.sum_prod_type] <;> ring_nf

/-- **4. A world for the field's end.** At every point, one context of two held rings: every ring is held, the
field is in step with the families, and the field is not nought. -/
theorem a_world_meets_the_fields_end_with_every_ring_held_and_a_field_not_nought :
    ∃ (F : V3 → Num4) (FF : FamilyField),
      (∀ p, ∀ c ∈ FF p, held c.1 ∧ held c.2) ∧ (∀ p, F p = numT (tallyOf (FF p))) ∧ ∀ p, F p ≠ ⟨0, 0, 0, 0⟩ := by
  refine ⟨fun _ => numT (tallyOf [((false, fun i => i.val % 3 == 0), (false, fun i => i.val % 3 == 0))]),
    fun _ => [((false, fun i => i.val % 3 == 0), (false, fun i => i.val % 3 == 0))], fun _ c hc => ?_,
    fun _ => rfl, fun _ h => ?_⟩
  · simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨by unfold held; decide, by unfold held; decide⟩
  · have := congrArg Num4.r h
    beta_reduce at this
    revert this
    decide

end APFOne.WorldsAtTheEnds

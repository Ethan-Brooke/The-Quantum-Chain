/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFPaper6_lead_L2_counts_one_and_two_at_a_time_by_tables_the_reverse_turns_over_read_a_collection_only_through_its_differences_so_call_4s_nothing_more_is_09_43s_said_of_runs
title: Lead L2. Counts one and two at a time, by tables the reverse turns over, read a collection only through its
 differences; so call 4's "nothing more" is 09:43's, said of runs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 09:54 Pacific: "Proceed", to this seat's next step:
 lead L2, the three "nothing more" sentences as one (the plan of 4 December 18:03, Phase 2). Rulings named, by the
 records on file: 19 November 09:43 HST, where ways meet what is counted is the ways one at a time and two at a
 time, and nothing further; record 104 with calls 2 and 3, the reverse turns every reading over; 20 November 13:52
 HST, a way's number is exactly what a count can read of it, and nothing more, as typed in pass 114 (hexact, with
 its half hmore); call 4 (record 109), a record that bears on places reads what is at a place, or a run of hops to
 it through the run's oriented count and nothing more; call 13 on ruling B (record 113), K1's table is the same in
 either order; record 107, a place is joined to its neighbours by ways; B01 and ruling A as row 371 reads them.
 Imported: row 371 (pass 372).
status: PROVED. Statements 1 to 5 are about any finite set of unit ways with a reverse that undoes itself, and any
 table. Statements 6 to 8 are about runs of hops on any number of axes, from named hypotheses. Statement 9 is a
 control written out.
statement: in words. A collection is a tally: how often each unit way is in it. Its differences are, for each unit
 way, how often it is in it less how often its reverse is.
 1. Where the reverse of the first way turns a table over, twice the count of two collections by that table is the
    count with the first replaced by its differences.
 2. The same on the second way.
 3. So where the reverse turns the table over on either way, counts one at a time (against any fixed tally) and
    two at a time read a collection only through its differences.
 4. Where the table is the same in either order, the sign on the first way gives it on the second.
 5. So 13:52's "nothing more" half (hmore) holds with the differences for the number: with the count two at a time
    for what a collection counts and meeting as adding tallies, two collections with one set of differences count
    the same with every collection beyond what each counts alone.
 6. A run's oriented count along an axis, taken hop by hop as row 371 takes it, is how often the hop forward is in
    it less how often the hop back is.
 7. So where every record that bears on places reads what is at a place, or counts the hops of the run to it one
    and two at a time by a table the hop back turns over on either hop, every such record reads what is at a place
    or reads the run through its oriented count: row 371's premise hkind, call 4.
 8. So, with B01 and ruling A, the places are the grid less its periods, as row 371, statement 5 has it, with call
    4's "nothing more" replaced by counts one and two hops at a time.
 9. Control: on one axis, with the table that is one everywhere (not turned over by the hop back), the empty run and
    a hop forward with a hop back have one oriented count, nought, and counts two at a time nought and four.
note: What it shows. Of the three "nothing more" sentences of lead L2, two carry no "nothing more" of their own.
 13:52's half hmore, and the half of call 4 that reads a run only through its count, both follow from 09:43's
 "nothing further" with the sign, once what is counted is a collection of unit ways and the number is its
 differences. Call 6 already stands on 09:43 (record 109). So one sentence, 09:43, carries the "nothing more" of all
 three. What 09:43 and the sign do not give: that a record bearing on places reads a run of hops at all, that the
 hop back along an axis is the hop's reverse, and 13:52's other half (one count, one number), which needs counts
 enough to tell differences apart. Statement 9 shows the sign is needed. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Theorems.Thm_APFPaper6_by_B01_with_ruling_A_and_a_run_of_hops_read_only_through_its_oriented_count_runs_of_one_count_reach_one_place_so_the_places_are_the_grid_up_to_its_periods
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFPaper6.LeadL2

/-- **1. Where the reverse of the first way turns a table over, twice a count is the count with the first
collection replaced by its differences.** -/
theorem twice_a_count_by_a_table_the_reverse_of_the_first_way_turns_over_is_the_count_of_the_first_collections_differences
    {H : Type*} [Fintype H] (rev : H → H) (hrev : Function.Involutive rev)
    (P : H → H → ℤ) (hP : ∀ h h', P (rev h) h' = -P h h') (t u : H → ℤ) :
    2 * ∑ h, ∑ h', t h * P h h' * u h' = ∑ h, ∑ h', (t h - t (rev h)) * P h h' * u h' := by
  have key : ∑ h, ∑ h', t (rev h) * P h h' * u h' = -∑ h, ∑ h', t h * P h h' * u h' := by
    have e := Equiv.sum_comp (hrev.toPerm rev) (fun h => ∑ h', t (rev h) * P h h' * u h')
    simp only [Function.Involutive.coe_toPerm, hrev _] at e
    rw [← e, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [hP]; ring
  simp only [sub_mul, Finset.sum_sub_distrib, key]; ring

/-- **2. The same on the second way.** -/
theorem twice_a_count_by_a_table_the_reverse_of_the_second_way_turns_over_is_the_count_of_the_second_collections_differences
    {H : Type*} [Fintype H] (rev : H → H) (hrev : Function.Involutive rev)
    (P : H → H → ℤ) (hP : ∀ h h', P h (rev h') = -P h h') (t u : H → ℤ) :
    2 * ∑ h, ∑ h', u h * P h h' * t h' = ∑ h, ∑ h', u h * P h h' * (t h' - t (rev h')) := by
  have e := twice_a_count_by_a_table_the_reverse_of_the_first_way_turns_over_is_the_count_of_the_first_collections_differences
    rev hrev (fun h h' => P h' h) (fun h h' => hP h' h) t u
  have sw : ∀ s : H → ℤ, ∑ h, ∑ h', u h * P h h' * s h' = ∑ h, ∑ h', s h * P h' h * u h' := by
    intro s
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
    ring
  rw [sw t, sw (fun h => t h - t (rev h))]
  exact e

/-- **3. So counts one and two at a time, by a table the reverse turns over on either way, read a collection only
through its differences.** -/
theorem counts_one_and_two_at_a_time_by_a_table_the_reverse_turns_over_read_a_collection_only_through_its_differences
    {H : Type*} [Fintype H] (rev : H → H) (hrev : Function.Involutive rev)
    (P : H → H → ℤ) (h1 : ∀ h h', P (rev h) h' = -P h h') (h2 : ∀ h h', P h (rev h') = -P h h')
    (m t t' : H → ℤ) (h : ∀ x, t x - t (rev x) = t' x - t' (rev x)) :
    ∑ x, ∑ y, t x * P x y * m y = ∑ x, ∑ y, t' x * P x y * m y ∧
      ∑ x, ∑ y, t x * P x y * t y = ∑ x, ∑ y, t' x * P x y * t' y := by
  have a : ∀ u : H → ℤ, ∑ x, ∑ y, t x * P x y * u y = ∑ x, ∑ y, t' x * P x y * u y := by
    intro u
    have e1 := twice_a_count_by_a_table_the_reverse_of_the_first_way_turns_over_is_the_count_of_the_first_collections_differences
      rev hrev P h1 t u
    have e2 := twice_a_count_by_a_table_the_reverse_of_the_first_way_turns_over_is_the_count_of_the_first_collections_differences
      rev hrev P h1 t' u
    simp only [h] at e1
    linarith
  have b : ∀ u : H → ℤ, ∑ x, ∑ y, u x * P x y * t y = ∑ x, ∑ y, u x * P x y * t' y := by
    intro u
    have e1 := twice_a_count_by_a_table_the_reverse_of_the_second_way_turns_over_is_the_count_of_the_second_collections_differences
      rev hrev P h2 t u
    have e2 := twice_a_count_by_a_table_the_reverse_of_the_second_way_turns_over_is_the_count_of_the_second_collections_differences
      rev hrev P h2 t' u
    simp only [h] at e1
    linarith
  exact ⟨a m, (a t).trans (b t')⟩

/-- **4. Where the table is the same in either order, the sign on the first way gives it on the second.** -/
theorem where_the_table_is_the_same_in_either_order_the_sign_on_the_first_way_gives_it_on_the_second
    {H : Type*} (rev : H → H) (P : H → H → ℤ) (hs : ∀ h h', P h h' = P h' h)
    (h1 : ∀ h h', P (rev h) h' = -P h h') : ∀ h h', P h (rev h') = -P h h' := by
  intro h h'
  rw [hs, h1, hs]

/-- **5. So 13:52's "nothing more" half holds with the differences for the number.** -/
theorem so_two_collections_with_one_set_of_differences_count_the_same_with_every_collection_beyond_what_each_counts_alone
    {H : Type*} [Fintype H] (rev : H → H) (hrev : Function.Involutive rev)
    (P : H → H → ℤ) (hs : ∀ h h', P h h' = P h' h) (h1 : ∀ h h', P (rev h) h' = -P h h')
    (t t' : H → ℤ) (h : ∀ x, t x - t (rev x) = t' x - t' (rev x)) (e : H → ℤ) :
    (∑ x, ∑ y, (t + e) x * P x y * (t + e) y) - (∑ x, ∑ y, t x * P x y * t y) -
        (∑ x, ∑ y, e x * P x y * e y) =
      (∑ x, ∑ y, (t' + e) x * P x y * (t' + e) y) - (∑ x, ∑ y, t' x * P x y * t' y) -
        (∑ x, ∑ y, e x * P x y * e y) := by
  have cross : ∀ s : H → ℤ, (∑ x, ∑ y, (s + e) x * P x y * (s + e) y) - (∑ x, ∑ y, s x * P x y * s y) -
      (∑ x, ∑ y, e x * P x y * e y) = 2 * ∑ x, ∑ y, s x * P x y * e y := by
    intro s
    have hc : ∑ x, ∑ y, e x * P x y * s y = ∑ x, ∑ y, s x * P x y * e y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hs]; ring
    have ex : ∑ x, ∑ y, (s + e) x * P x y * (s + e) y = ∑ x, ∑ y, s x * P x y * s y +
        ∑ x, ∑ y, s x * P x y * e y + ∑ x, ∑ y, e x * P x y * s y + ∑ x, ∑ y, e x * P x y * e y := by
      simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]; ring
    rw [ex, hc]; ring
  rw [cross t, cross t',
    (counts_one_and_two_at_a_time_by_a_table_the_reverse_turns_over_read_a_collection_only_through_its_differences
      rev hrev P h1 (where_the_table_is_the_same_in_either_order_the_sign_on_the_first_way_gives_it_on_the_second
        rev P hs h1) e t t' h).1]

/-- **6. A run's oriented count along an axis is how often the hop forward is in it less how often the hop back
is.** -/
theorem a_runs_oriented_count_is_how_often_the_hop_forward_is_in_it_less_how_often_the_hop_back_is {d : ℕ}
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (hc0 : cnt [] = 0)
    (hcc : ∀ h w, cnt (h :: w) = (if h.2 then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (w : List (Fin d × Bool)) (i : Fin d) :
    cnt w i = (w.count (i, true) : ℤ) - (w.count (i, false) : ℤ) := by
  induction w with
  | nil => simp [hc0]
  | cons h w ih =>
    rw [hcc, Pi.add_apply, ih]
    obtain ⟨j, b⟩ := h
    by_cases hj : j = i
    · subst hj
      cases b <;> simp <;> ring
    · cases b <;> simp [Ne.symm hj, hj]

/-- **7. So where every record bearing on places reads what is at a place, or counts the hops of the run to it one
and two at a time by a table the hop back turns over, call 4 holds.** -/
theorem so_where_records_count_the_hops_of_a_run_one_and_two_at_a_time_by_tables_the_hop_back_turns_over_they_read_a_run_only_through_its_oriented_count
    {Q C ι : Type*} {d : ℕ}
    (reach : List (Fin d × Bool) → Q) (cnt : List (Fin d × Bool) → Fin d → ℤ)
    (hc0 : cnt [] = 0)
    (hcc : ∀ h w, cnt (h :: w) = (if h.2 then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (ρ : ι → Q → Bool) (ctx : Q → C)
    (hrec : ∀ k, (∃ l : C → Bool, ∀ p, ρ k p = l (ctx p)) ∨
      (∃ (T : Fin d × Bool → Fin d × Bool → ℤ) (m : Fin d × Bool → ℤ) (g : ℤ → ℤ → Bool),
        (∀ h h', T (h.1, !h.2) h' = -T h h') ∧ (∀ h h', T h (h'.1, !h'.2) = -T h h') ∧
        ∀ w, ρ k (reach w) = g (∑ x, ∑ y, (w.count x : ℤ) * T x y * m y)
          (∑ x, ∑ y, (w.count x : ℤ) * T x y * (w.count y : ℤ)))) :
    ∀ k, (∃ l : C → Bool, ∀ p, ρ k p = l (ctx p)) ∨
      (∃ f : (Fin d → ℤ) → Bool, ∀ w, ρ k (reach w) = f (cnt w)) := by
  intro k
  rcases hrec k with hl | ⟨T, m, g, h1, h2, hg⟩
  · exact Or.inl hl
  right
  classical
  have hinv : Function.Involutive (fun x : Fin d × Bool => (x.1, !x.2)) := fun x => by simp
  have dep : ∀ w w', cnt w = cnt w' → ρ k (reach w) = ρ k (reach w') := by
    intro w w' hw
    have hd : ∀ x : Fin d × Bool, (w.count x : ℤ) - (w.count (x.1, !x.2) : ℤ) =
        (w'.count x : ℤ) - (w'.count (x.1, !x.2) : ℤ) := by
      rintro ⟨i, b⟩
      have e := congrFun hw i
      rw [a_runs_oriented_count_is_how_often_the_hop_forward_is_in_it_less_how_often_the_hop_back_is cnt hc0 hcc,
        a_runs_oriented_count_is_how_often_the_hop_forward_is_in_it_less_how_often_the_hop_back_is cnt hc0 hcc] at e
      cases b <;> simp only [Bool.not_true, Bool.not_false] <;> linarith
    obtain ⟨a, b⟩ :=
      counts_one_and_two_at_a_time_by_a_table_the_reverse_turns_over_read_a_collection_only_through_its_differences
        (fun x : Fin d × Bool => (x.1, !x.2)) hinv T h1 h2 m (fun x => (w.count x : ℤ))
        (fun x => (w'.count x : ℤ)) hd
    rw [hg, hg, a, b]
  refine ⟨fun v => if hv : ∃ w, cnt w = v then ρ k (reach (Classical.choose hv)) else false, fun w => ?_⟩
  have hv : ∃ w', cnt w' = cnt w := ⟨w, rfl⟩
  show ρ k (reach w) = dite (∃ w', cnt w' = cnt w) (fun hv => ρ k (reach (Classical.choose hv))) (fun _ => false)
  rw [dif_pos hv]
  exact dep _ _ (Classical.choose_spec hv).symm

/-- **8. So, with B01 and ruling A, the places are the grid less its periods, with call 4's "nothing more" replaced
by counts one and two hops at a time.** -/
theorem so_with_B01_and_ruling_A_the_places_are_the_grid_less_its_periods_from_counts_of_hops_one_and_two_at_a_time
    {Q C ι : Type*} {d : ℕ}
    (hop : Fin d × Bool → Q → Q) (o : Q)
    (reach : List (Fin d × Bool) → Q) (cnt : List (Fin d × Bool) → Fin d → ℤ)
    (hr0 : reach [] = o) (hrc : ∀ h w, reach (h :: w) = hop h (reach w))
    (hc0 : cnt [] = 0)
    (hcc : ∀ h w, cnt (h :: w) = (if h.2 then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (hconn : ∀ p, ∃ w, reach w = p)
    (ρ : ι → Q → Bool) (ctx : Q → C)
    (hB01 : ∀ p q, (∀ k, ρ k p = ρ k q) → p = q) (hA : ∀ p q, ctx p = ctx q)
    (hrec : ∀ k, (∃ l : C → Bool, ∀ p, ρ k p = l (ctx p)) ∨
      (∃ (T : Fin d × Bool → Fin d × Bool → ℤ) (m : Fin d × Bool → ℤ) (g : ℤ → ℤ → Bool),
        (∀ h h', T (h.1, !h.2) h' = -T h h') ∧ (∀ h h', T h (h'.1, !h'.2) = -T h h') ∧
        ∀ w, ρ k (reach w) = g (∑ x, ∑ y, (w.count x : ℤ) * T x y * m y)
          (∑ x, ∑ y, (w.count x : ℤ) * T x y * (w.count y : ℤ)))) :
    ∃ φ : (Fin d → ℤ) → Q, Function.Surjective φ ∧ φ 0 = o ∧ (∀ w, φ (cnt w) = reach w) ∧
      (∀ i v, φ (v + Pi.single i 1) = hop (i, true) (φ v)) ∧
      (∀ i v, φ (v - Pi.single i 1) = hop (i, false) (φ v)) ∧
      (∀ u v, φ u = φ v ↔ φ (u - v) = o) :=
  APFPaper6.GridFromRecords.so_the_places_are_the_whole_points_less_the_periods hop o reach cnt hr0 hrc hc0 hcc
    hconn ρ ctx hB01 hA
    (so_where_records_count_the_hops_of_a_run_one_and_two_at_a_time_by_tables_the_hop_back_turns_over_they_read_a_run_only_through_its_oriented_count
      reach cnt hc0 hcc ρ ctx hrec)

/-- **9. Control: without the sign, a count two at a time reads more than the oriented count.** -/
theorem control_with_a_table_the_hop_back_does_not_turn_over_two_runs_of_one_oriented_count_count_nought_and_four :
    (∀ i : Fin 1, (([] : List (Fin 1 × Bool)).count (i, true) : ℤ) - (([] : List (Fin 1 × Bool)).count (i, false) : ℤ) =
      (([(0, true), (0, false)] : List (Fin 1 × Bool)).count (i, true) : ℤ) -
        (([(0, true), (0, false)] : List (Fin 1 × Bool)).count (i, false) : ℤ)) ∧
    (∑ x : Fin 1 × Bool, ∑ y : Fin 1 × Bool,
      (([] : List (Fin 1 × Bool)).count x : ℤ) * 1 * (([] : List (Fin 1 × Bool)).count y : ℤ)) = 0 ∧
    (∑ x : Fin 1 × Bool, ∑ y : Fin 1 × Bool,
      (([(0, true), (0, false)] : List (Fin 1 × Bool)).count x : ℤ) * 1 *
        (([(0, true), (0, false)] : List (Fin 1 × Bool)).count y : ℤ)) = 4 ∧
    ¬ (∀ h h' : Fin 1 × Bool, (fun (_ _ : Fin 1 × Bool) => (1 : ℤ)) (h.1, !h.2) h' =
      -(fun (_ _ : Fin 1 × Bool) => (1 : ℤ)) h h') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i; decide
  · simp
  · decide
  · intro hh; have := hh (0, true) (0, true); norm_num at this

end APFPaper6.LeadL2

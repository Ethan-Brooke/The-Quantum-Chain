/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper6_where_a_place_is_fixed_by_the_oriented_count_of_the_hops_to_it_the_places_are_the_grid_and_its_hops_commute_without_orientation_or_that_count_they_need_not_be
title: Where a place is fixed by the oriented count of the hops to it, the places are the grid and its hops
 commute; without orientation, or without that count, they need not be
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-04 16:37 Pacific: "we have to link the place to both as the
 bridge I think. even if a mrk is in superposition, it still has a spacial relationship with what is around it
 - ah, so it is the context at a pint on the grid?"; and 16:48: "2 familt, 1- lets derive the grid", taken as
 record 107: a place is the family of contexts at a point, and the grid is to be derived, not ruled. Rulings
 used, by the records on file: 21 November 10:31 HST, A, where nothing is held the rule is the same at every
 place, and B, in one record a way reaches only a neighbouring place (that record says it is not a ruling that
 the places stand on a grid); 19 November 13:31 HST, a place with three directions. Orientation: rows 368 and
 369, the reverse counts as minus the way (record 104 with 20 November 13:10 HST), read here of a hop and its
 way back. The queue of 21 November, item 4: in the published proof the grid comes from A with one more
 assumption, that the places can be laid out in ordinary space. Imported: Mathlib only.
status: PROVED, for any number of axes. Hypotheses, each named: (hstep, hback) a count of the hops along each
 axis, read with orientation, goes up one on a hop to one side and down one on a hop to the other; (hinj) a
 place is told apart from another only by that count; (ho) a place where the count is nought. The last two
 are the sentence the grid rests on, the published work's "laid out in ordinary space" made precise. That
 sentence is this seat's reading, put for the author, and not ruled. Controls 6 and 7 show it and the
 orientation are each needed.
statement: in words.
 1. (where_places_are_told_apart_by_the_oriented_count_any_two_hops_commute) Hops along any two headings
    commute.
 2. (so_a_hop_and_its_way_back_return) A hop and the hop to the other side of its axis come back.
 3. (so_every_point_of_the_grid_is_a_place) Every whole point is the count of some place.
 4. (so_the_places_are_the_grid) The count is a one-to-one match of the places with the whole points, taking
    the place of nought count to the origin and each hop to a unit step on its side of its axis.
 5. (the_grid_is_the_same_at_every_place) On the whole points, for any two points a shift takes the one to the
    other and goes with every hop: the grid meets A.
 6. (control_a_world_the_same_at_every_place_whose_hops_come_back_and_do_not_commute) Control: a world of
    six places, the turns of three things, the same at every place, whose hops come back, in which two hops
    along different axes do not commute; so no oriented count of hops tells its places apart. A and B alone
    do not give the grid.
 7. (control_counts_that_do_not_read_orientation_give_the_corners_of_a_cube) Control: where the count reads
    only whether each axis is crossed, as Spencer-Brown's crossing does, a hop done twice comes back, a hop
    to either side is the same hop, the places are the eight corners of a cube, and no oriented count fits.
note: What it shows. Given oriented counts, the grid comes from one sentence: a place is told apart from
 another only by the oriented count of the hops to it. Without orientation the same sentence gives a cube:
 crossing twice is no crossing, the law of crossing. With orientation, the sign derived in rows 368 and 369,
 a hop forward twice is two forward, and the axis is the whole numbers. A is said of where nothing is held,
 so the grid is derived there. No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

set_option autoImplicit false

namespace APFPaper6.GridFromCounts

/-- **1. Where places are told apart by the oriented count, any two hops commute.** -/
theorem where_places_are_told_apart_by_the_oriented_count_any_two_hops_commute {P : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P) (pos : P → Fin d → ℤ)
    (hstep : ∀ i p, pos (hop (i, true) p) = pos p + Pi.single i 1)
    (hback : ∀ i p, pos (hop (i, false) p) = pos p - Pi.single i 1)
    (hinj : Function.Injective pos) (h k : Fin d × Bool) (p : P) :
    hop h (hop k p) = hop k (hop h p) := by
  apply hinj
  obtain ⟨i, s⟩ := h
  obtain ⟨j, t⟩ := k
  cases s <;> cases t <;> simp only [hstep, hback] <;> abel

/-- **2. So a hop and its way back return.** -/
theorem so_a_hop_and_its_way_back_return {P : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P) (pos : P → Fin d → ℤ)
    (hstep : ∀ i p, pos (hop (i, true) p) = pos p + Pi.single i 1)
    (hback : ∀ i p, pos (hop (i, false) p) = pos p - Pi.single i 1)
    (hinj : Function.Injective pos) (i : Fin d) (p : P) :
    hop (i, false) (hop (i, true) p) = p ∧ hop (i, true) (hop (i, false) p) = p := by
  constructor <;> apply hinj <;> simp only [hstep, hback] <;> abel

/-- **3. So every whole point is the count of some place.** -/
theorem so_every_point_of_the_grid_is_a_place {P : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P) (pos : P → Fin d → ℤ)
    (hstep : ∀ i p, pos (hop (i, true) p) = pos p + Pi.single i 1)
    (hback : ∀ i p, pos (hop (i, false) p) = pos p - Pi.single i 1)
    (o : P) (ho : pos o = 0) (v : Fin d → ℤ) : ∃ p, pos p = v := by
  have up : ∀ (i : Fin d) (n : ℤ) (w : Fin d → ℤ), (∃ p, pos p = w) → ∃ p, pos p = w + Pi.single i n := by
    intro i n
    induction n using Int.induction_on with
    | zero => intro w hw; simpa using hw
    | succ m ih =>
      intro w hw
      obtain ⟨p, hp⟩ := ih w hw
      exact ⟨hop (i, true) p, by rw [hstep, hp, Pi.single_add, add_assoc]⟩
    | pred m ih =>
      intro w hw
      obtain ⟨p, hp⟩ := ih w hw
      exact ⟨hop (i, false) p, by rw [hback, hp, Pi.single_sub, add_sub_assoc]⟩
  have hs : ∀ s : Finset (Fin d), ∃ p, pos p = ∑ i ∈ s, Pi.single i (v i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨o, by simp [ho]⟩
    | insert a s ha ih =>
      obtain ⟨p, hp⟩ := up a (v a) _ ih
      exact ⟨p, by rw [hp, Finset.sum_insert ha, add_comm]⟩
  obtain ⟨p, hp⟩ := hs Finset.univ
  exact ⟨p, by rw [hp, Finset.univ_sum_single]⟩

/-- **4. So the places are the grid.** -/
theorem so_the_places_are_the_grid {P : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P) (pos : P → Fin d → ℤ)
    (hstep : ∀ i p, pos (hop (i, true) p) = pos p + Pi.single i 1)
    (hback : ∀ i p, pos (hop (i, false) p) = pos p - Pi.single i 1)
    (hinj : Function.Injective pos) (o : P) (ho : pos o = 0) :
    ∃ e : P ≃ (Fin d → ℤ), e o = 0 ∧ (∀ i p, e (hop (i, true) p) = e p + Pi.single i 1) ∧
      (∀ i p, e (hop (i, false) p) = e p - Pi.single i 1) :=
  ⟨Equiv.ofBijective pos ⟨hinj, so_every_point_of_the_grid_is_a_place hop pos hstep hback o ho⟩,
    ho, hstep, hback⟩

/-- **5. The grid is the same at every place.** -/
theorem the_grid_is_the_same_at_every_place {d : ℕ} (v w : Fin d → ℤ) :
    ∃ T : (Fin d → ℤ) → (Fin d → ℤ), T v = w ∧ ∀ (i : Fin d) (x : Fin d → ℤ),
      T (x + Pi.single i 1) = T x + Pi.single i 1 ∧ T (x - Pi.single i 1) = T x - Pi.single i 1 := by
  refine ⟨fun x => x + (w - v), ?_, fun i x => ⟨?_, ?_⟩⟩ <;> beta_reduce <;> abel

/-- **6. Control: the same at every place, hops come back, and they do not commute.** -/
theorem control_a_world_the_same_at_every_place_whose_hops_come_back_and_do_not_commute :
    let g : Fin 3 → Equiv.Perm (Fin 3) := ![Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2]
    let hop : Fin 3 × Bool → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) :=
      fun h p => if h.2 then p * g h.1 else p * (g h.1)⁻¹
    (∀ i p, hop (i, false) (hop (i, true) p) = p ∧ hop (i, true) (hop (i, false) p) = p) ∧
      (∀ p q : Equiv.Perm (Fin 3), ∃ T : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3),
        T p = q ∧ ∀ h x, T (hop h x) = hop h (T x)) ∧
      hop (0, true) (hop (1, true) 1) ≠ hop (1, true) (hop (0, true) 1) ∧
      ¬ ∃ pos : Equiv.Perm (Fin 3) → Fin 3 → ℤ,
        (∀ i p, pos (hop (i, true) p) = pos p + Pi.single i 1) ∧
        (∀ i p, pos (hop (i, false) p) = pos p - Pi.single i 1) ∧ Function.Injective pos := by
  intro g hop
  have hne : hop (0, true) (hop (1, true) 1) ≠ hop (1, true) (hop (0, true) 1) := by decide
  refine ⟨fun i p => ⟨?_, ?_⟩, fun p q => ⟨fun x => q * p⁻¹ * x, ?_, fun h x => ?_⟩, hne, ?_⟩
  · simp [hop]
  · simp [hop]
  · simp
  · by_cases hh : h.2 = true <;> simp [hop, hh, mul_assoc]
  · rintro ⟨pos, hs, hb, hi⟩
    exact hne (where_places_are_told_apart_by_the_oriented_count_any_two_hops_commute hop pos hs hb hi
      (0, true) (1, true) 1)

/-- **7. Control: counts that do not read orientation give the corners of a cube.** -/
theorem control_counts_that_do_not_read_orientation_give_the_corners_of_a_cube :
    let hop : Fin 3 × Bool → (Fin 3 → Bool) → (Fin 3 → Bool) := fun h p => Function.update p h.1 (!p h.1)
    (∀ i p, hop (i, true) (hop (i, true) p) = p) ∧ (∀ i p, hop (i, true) p = hop (i, false) p) ∧
      Fintype.card (Fin 3 → Bool) = 8 ∧
      ¬ ∃ pos : (Fin 3 → Bool) → Fin 3 → ℤ, ∀ i p, pos (hop (i, true) p) = pos p + Pi.single i 1 := by
  intro hop
  have h2 : ∀ i p, hop (i, true) (hop (i, true) p) = p := by
    intro i p
    simp [hop]
  refine ⟨h2, fun i p => rfl, by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; rfl, ?_⟩
  rintro ⟨pos, hs⟩
  have e := congrArg pos (h2 0 (fun _ => false))
  rw [hs, hs] at e
  have e0 := congrFun e 0
  simp only [Pi.add_apply, Pi.single_eq_same] at e0
  omega

end APFPaper6.GridFromCounts

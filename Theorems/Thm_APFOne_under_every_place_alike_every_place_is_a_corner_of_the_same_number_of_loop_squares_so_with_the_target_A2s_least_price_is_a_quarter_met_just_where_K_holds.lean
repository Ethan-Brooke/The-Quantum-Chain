/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-08; not gated, not reviewed)
name: APFOne_under_every_place_alike_every_place_is_a_corner_of_the_same_number_of_loop_squares_so_with_the_target_A2s_least_price_is_a_quarter_met_just_where_K_holds
title: In space, under every place alike, every place is a corner of the same number of loop squares, so A2's price for each place, a quarter for each loop square at it, is the same at every place. With a loop square at every place it is at least a quarter, and it is a quarter just where K holds; the tube form meets it. With the target read through the four loop tables at every place, closure and A2's least price, K follows, and with it row 500's ends
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 16:04 Pacific: "51 b". Call 51 of the TEE_UP of 16:01,
 option (b): type K first, as A2's cheapest under H. Record 135 (a), (b) and (c). Row 496 (a corner, K in space,
 closure, the plane section); row 500 (the 24 proper turns, every place alike, a turned corner, the tube form
 meets K, closure and every place alike); row 501 (a place sees its unit through its four loop tables just where
 some flux beside it is odd; in space, row 500's ends from a loop square across the third axis whose corner sees
 its unit).
status: PROVED as stated, about the SUPPLIED world and the flux on the squares of the grid. Nothing is derived from
 the inputs.
statement: in words.
 1. Every square a place is a corner of is one of its twelve, so the loop squares at a place are finitely many.
 2. A turn of the grid sends distinct axes to distinct axes and distinct places to distinct places, so a turn and
    move sends distinct squares to distinct squares.
 3. A turn and move that keeps the flux carries the loop squares at a place to loop squares at its image, so the
    number of loop squares at the image is no less.
 4. So under every place alike, every place is a corner of the same number of loop squares.
 5. K in space is: every place is a corner of exactly one loop square.
 6. A2's price at a place with a loop square is at least a quarter; it is a quarter just where the place has one
    loop square.
 7. So under every place alike, with a loop square at every place: A2's price is the same at every place, at
    least a quarter, and a quarter just where K holds.
 8. The tube form meets every place alike, has a loop square at every place, and its price is a quarter.
 9. A place that sees its unit through its four loop tables is a corner of a loop square across the third axis,
    where the flux across the third axis is the links' loop counts.
 10. So, in space: every place alike, closure, the target through the four loop tables at every place, and A2's
    least price give K, no tube across the first two axes, the tube array in every section the same at every
    height, an odd count whose count or its reverse is every count, and one hand for the world or the
    checkerboard (row 500).
note: Item 6 reads record 135 (c), one record for each loop square, as a price for each place: each loop square's
 record shared among its four corners. Under every place alike the price is the same at every place (item 4), so
 it is also the price for each place of the whole grid. The least is over the fluxes meeting every place alike with
 a loop square at every place; the tube form shows it is met. The axis is named by reading the target through the
 loop words in the plane of the first two axes. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheLoopSquaresAtAPlaceTheTwelveSquaresAPlaceIsACornerOfAndAsPriceForEachPlaceOneRecordForEachLoopSquareSharedAmongItsFourCorners
import Theorems.Thm_APFOne_the_four_loop_tables_at_a_place_read_the_flux_beside_it_as_a_quarter_turn_so_they_see_the_unit_just_where_that_flux_is_odd_and_under_K_the_target_makes_every_count_odd
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFOne.TubesInSpace

theorem a_corner_square_is_one_of_the_twelve (p : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 p n c) :
    (n, c) ∈ Set.range (cornerSq p) := by
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨p1, p2, p3⟩ := p
  fin_cases n
  · obtain ⟨h1, h2 | h2, h3 | h3⟩ := h
    · refine ⟨(0, 0, 0), ?_⟩
      dsimp only at h1 h2 h3
      simp [cornerSq]
      omega
    · exact ⟨(0, 0, 1), by dsimp only at h1 h2 h3; simp [cornerSq]; omega⟩
    · exact ⟨(0, 1, 0), by dsimp only at h1 h2 h3; simp [cornerSq]; omega⟩
    · exact ⟨(0, 1, 1), by dsimp only at h1 h2 h3; simp [cornerSq]; omega⟩
  · obtain ⟨h1, h2 | h2, h3 | h3⟩ := h
    · exact ⟨(1, 0, 0), by dsimp only at h1 h2 h3; simp [cornerSq]; omega⟩
    · exact ⟨(1, 0, 1), by dsimp only at h1 h2 h3; simp [cornerSq]; omega⟩
    · exact ⟨(1, 1, 0), by dsimp only at h1 h2 h3; simp [cornerSq]; omega⟩
    · exact ⟨(1, 1, 1), by dsimp only at h1 h2 h3; simp [cornerSq]; omega⟩
  · obtain ⟨h1, h2 | h2, h3 | h3⟩ := h
    · exact ⟨(2, 0, 0), by dsimp only at h1 h2 h3; simp [cornerSq]; omega⟩
    · exact ⟨(2, 0, 1), by dsimp only at h1 h2 h3; simp [cornerSq]; omega⟩
    · exact ⟨(2, 1, 0), by dsimp only at h1 h2 h3; simp [cornerSq]; omega⟩
    · exact ⟨(2, 1, 1), by dsimp only at h1 h2 h3; simp [cornerSq]; omega⟩

theorem the_loop_squares_at_a_place_are_finite (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) (p : ℤ × ℤ × ℤ) :
    (loopSquaresAt f p).Finite :=
  (Set.finite_range (cornerSq p)).subset fun nc h => a_corner_square_is_one_of_the_twelve p nc.1 nc.2 h.2

theorem axisImg_inj : ∀ (r : Fin 24) (n n' : Fin 3), axisImg r n = axisImg r n' → n = n' := by decide

theorem rot_inj (r : Fin 24) (c c' : ℤ × ℤ × ℤ) (h : rot r c = rot r c') : c = c' := by
  obtain ⟨k, hk⟩ := r
  obtain ⟨a, b, d⟩ := c
  obtain ⟨a', b', d'⟩ := c'
  interval_cases k <;> simp only [rot, Prod.mk.injEq] at h ⊢ <;> omega

theorem imgLower_inj (r : Fin 24) (t : ℤ × ℤ × ℤ) (n : Fin 3) (c c' : ℤ × ℤ × ℤ)
    (h : imgLower r t n c = imgLower r t n c') : c = c' := by
  apply rot_inj r
  simp only [imgLower, vadd3, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem a_kept_turn_and_move_carries_the_loop_squares_at_a_place_to_those_at_its_image
    (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) (r : Fin 24) (t : ℤ × ℤ × ℤ) (hk : keeps3 f r t) (p : ℤ × ℤ × ℤ)
    (nc : Fin 3 × (ℤ × ℤ × ℤ)) (h : nc ∈ loopSquaresAt f p) :
    (axisImg r nc.1, imgLower r t nc.1 nc.2) ∈ loopSquaresAt f (act r t p) := by
  refine ⟨?_, corner_image r t p nc.1 nc.2 h.2⟩
  show f (axisImg r nc.1) (imgLower r t nc.1 nc.2) ≠ 0
  rw [hk]
  exact pm_mul_ne _ (sgn_pm r nc.1) _ h.1

theorem a_kept_turn_and_move_does_not_lessen_the_number_of_loop_squares_at_a_place
    (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) (r : Fin 24) (t : ℤ × ℤ × ℤ) (hk : keeps3 f r t) (p : ℤ × ℤ × ℤ) :
    (loopSquaresAt f p).ncard ≤ (loopSquaresAt f (act r t p)).ncard := by
  refine Set.ncard_le_ncard_of_injOn (fun nc => (axisImg r nc.1, imgLower r t nc.1 nc.2))
    (a_kept_turn_and_move_carries_the_loop_squares_at_a_place_to_those_at_its_image f r t hk p) ?_
    (the_loop_squares_at_a_place_are_finite f _)
  rintro ⟨n, c⟩ - ⟨n', c'⟩ - e
  simp only [Prod.mk.injEq] at e
  have hn := axisImg_inj r n n' e.1
  subst hn
  rw [imgLower_inj r t n c c' e.2]

theorem under_every_place_alike_every_place_is_a_corner_of_the_same_number_of_loop_squares
    (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) (hH : H3 f) (p q : ℤ × ℤ × ℤ) :
    (loopSquaresAt f p).ncard = (loopSquaresAt f q).ncard := by
  obtain ⟨r, t, hk, e⟩ := hH p q
  obtain ⟨r', t', hk', e'⟩ := hH q p
  have h1 := a_kept_turn_and_move_does_not_lessen_the_number_of_loop_squares_at_a_place f r t hk p
  have h2 := a_kept_turn_and_move_does_not_lessen_the_number_of_loop_squares_at_a_place f r' t' hk' q
  rw [e] at h1
  rw [e'] at h2
  omega

theorem K_is_one_loop_square_at_every_place (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) :
    K3 f ↔ ∀ p, (loopSquaresAt f p).ncard = 1 := by
  apply forall_congr'
  intro v
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨a, ha, hu⟩
    exact ⟨a, Set.eq_singleton_iff_unique_mem.mpr ⟨ha, fun y hy => hu y hy⟩⟩
  · rintro ⟨a, h⟩
    obtain ⟨ha, hu⟩ := Set.eq_singleton_iff_unique_mem.mp h
    exact ⟨a, ha, fun y hy => hu y hy⟩

theorem a_loop_square_at_a_place_puts_the_price_there_at_a_quarter_or_more (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4)
    (p : ℤ × ℤ × ℤ) (h : (loopSquaresAt f p).Nonempty) : 1 / 4 ≤ pricePerPlace f p := by
  have h1 : 0 < (loopSquaresAt f p).ncard := (Set.ncard_pos (the_loop_squares_at_a_place_are_finite f p)).mpr h
  have h2 : (1 : ℚ) ≤ ((loopSquaresAt f p).ncard : ℚ) := by exact_mod_cast h1
  unfold pricePerPlace
  linarith

theorem the_price_at_a_place_is_a_quarter_just_where_it_has_one_loop_square (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4)
    (p : ℤ × ℤ × ℤ) : pricePerPlace f p = 1 / 4 ↔ (loopSquaresAt f p).ncard = 1 := by
  unfold pricePerPlace
  constructor
  · intro h
    have h' : ((loopSquaresAt f p).ncard : ℚ) = 1 := by linarith
    exact_mod_cast h'
  · intro h
    rw [h]
    norm_num

theorem under_every_place_alike_with_a_loop_square_at_every_place_A2s_price_is_the_same_at_every_place_at_least_a_quarter_and_a_quarter_just_where_K_holds
    (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) (hH : H3 f) (ht : ∀ p, (loopSquaresAt f p).Nonempty) :
    (∀ p q, pricePerPlace f p = pricePerPlace f q) ∧ (∀ p, 1 / 4 ≤ pricePerPlace f p) ∧
      ((∃ p, pricePerPlace f p = 1 / 4) ↔ K3 f) := by
  refine ⟨fun p q => ?_, fun p => a_loop_square_at_a_place_puts_the_price_there_at_a_quarter_or_more f p (ht p), ?_⟩
  · unfold pricePerPlace
    rw [under_every_place_alike_every_place_is_a_corner_of_the_same_number_of_loop_squares f hH p q]
  · rw [K_is_one_loop_square_at_every_place]
    constructor
    · rintro ⟨p, hp⟩ q
      rw [← under_every_place_alike_every_place_is_a_corner_of_the_same_number_of_loop_squares f hH p q]
      exact (the_price_at_a_place_is_a_quarter_just_where_it_has_one_loop_square f p).mp hp
    · intro h
      exact ⟨(0, 0, 0), (the_price_at_a_place_is_a_quarter_just_where_it_has_one_loop_square f _).mpr (h _)⟩

theorem the_tube_form_meets_every_place_alike_has_a_loop_square_at_every_place_and_its_price_is_a_quarter :
    H3 tubeFlux ∧ (∀ p, (loopSquaresAt tubeFlux p).Nonempty) ∧ ∀ p, pricePerPlace tubeFlux p = 1 / 4 := by
  have hK := (K_is_one_loop_square_at_every_place tubeFlux).mp the_tube_form_meets_K3
  refine ⟨the_tube_form_meets_H3, fun p => ?_, fun p =>
    (the_price_at_a_place_is_a_quarter_just_where_it_has_one_loop_square tubeFlux p).mpr (hK p)⟩
  obtain ⟨a, ha, -⟩ := the_tube_form_meets_K3 p
  exact ⟨a, ha⟩

theorem an_odd_sum_has_a_part_not_nought (a b : ZMod 4) (h : a + b = 1 ∨ a + b = 3) : a ≠ 0 ∨ b ≠ 0 := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exfalso; rw [ha, hb] at h; revert h; decide
    · exact Or.inr hb
  · exact Or.inl ha

theorem a_place_seeing_its_unit_through_its_four_loop_tables_is_a_corner_of_a_loop_square_across_the_third_axis
    (L : Fin 3 → APFPaper6.TurnRule3.V3 → ZMod 4) (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4)
    (hf : ∀ c : ℤ × ℤ × ℤ, f 2 c = APFOne.TheHandOfAPlace.loopXY L ⟨c.1, c.2.1, c.2.2⟩) (p : ℤ × ℤ × ℤ)
    (hsee : APFOne.TheHandOfAPlace.seesTheUnit L ⟨p.1, p.2.1, p.2.2⟩) : ∃ c, f 2 c ≠ 0 ∧ corner3 p 2 c := by
  obtain ⟨p1, p2, p3⟩ := p
  rw [APFOne.TheHandOfAPlace.a_place_sees_its_unit_through_its_four_loop_tables_just_where_the_flux_on_some_side_of_it_is_odd]
    at hsee
  unfold APFOne.TheHandOfAPlace.eastFlux APFOne.TheHandOfAPlace.westFlux APFOne.TheHandOfAPlace.southFlux
    APFOne.TheHandOfAPlace.northFlux at hsee
  have e0 : f 2 (p1, p2, p3) = APFOne.TheHandOfAPlace.loopXY L ⟨p1, p2, p3⟩ := hf _
  have e1 : f 2 (p1 - 1, p2, p3) = APFOne.TheHandOfAPlace.loopXY L (APFPaper6.MarkGrid.behind 0 ⟨p1, p2, p3⟩) := hf _
  have e2 : f 2 (p1, p2 - 1, p3) = APFOne.TheHandOfAPlace.loopXY L (APFPaper6.MarkGrid.behind 1 ⟨p1, p2, p3⟩) := hf _
  have e3 : f 2 (p1 - 1, p2 - 1, p3) = APFOne.TheHandOfAPlace.loopXY L
      (APFPaper6.MarkGrid.behind 1 (APFPaper6.MarkGrid.behind 0 ⟨p1, p2, p3⟩)) := hf _
  have c0 : corner3 (p1, p2, p3) 2 (p1, p2, p3) := ⟨rfl, Or.inl (by simp), Or.inl (by simp)⟩
  have c1 : corner3 (p1, p2, p3) 2 (p1 - 1, p2, p3) := ⟨rfl, Or.inr (by simp), Or.inl (by simp)⟩
  have c2 : corner3 (p1, p2, p3) 2 (p1, p2 - 1, p3) := ⟨rfl, Or.inl (by simp), Or.inr (by simp)⟩
  have c3 : corner3 (p1, p2, p3) 2 (p1 - 1, p2 - 1, p3) := ⟨rfl, Or.inr (by simp), Or.inr (by simp)⟩
  rcases hsee with h | h | h | h <;> rcases an_odd_sum_has_a_part_not_nought _ _ h with h' | h'
  · exact ⟨_, by rw [e0]; exact h', c0⟩
  · exact ⟨_, by rw [e2]; exact h', c2⟩
  · exact ⟨_, by rw [e1]; exact h', c1⟩
  · exact ⟨_, by rw [e3]; exact h', c3⟩
  · exact ⟨_, by rw [e2]; exact h', c2⟩
  · exact ⟨_, by rw [e3]; exact h', c3⟩
  · exact ⟨_, by rw [e0]; exact h', c0⟩
  · exact ⟨_, by rw [e1]; exact h', c1⟩

theorem in_space_every_place_alike_closure_the_target_at_every_place_and_A2s_least_price_give_K_and_the_tube_array_in_every_section
    (L : Fin 3 → APFPaper6.TurnRule3.V3 → ZMod 4) (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4)
    (hf : ∀ c : ℤ × ℤ × ℤ, f 2 c = APFOne.TheHandOfAPlace.loopXY L ⟨c.1, c.2.1, c.2.2⟩)
    (hH : H3 f) (hC : closure f)
    (hsee : ∀ p : ℤ × ℤ × ℤ, APFOne.TheHandOfAPlace.seesTheUnit L ⟨p.1, p.2.1, p.2.2⟩)
    (hcheap : ∃ p, pricePerPlace f p = 1 / 4) :
    K3 f ∧ (∀ c, f 0 c = 0 ∧ f 1 c = 0) ∧
      (∃ s0, ∀ z', section3 f z' = APFOne.TilingUnderH.tubeArray s0) ∧
      (∃ x y z : ℤ, (f 2 (x, y, z) = 1 ∨ f 2 (x, y, z) = 3) ∧
        ∀ n c, f n c ≠ 0 → f n c = f 2 (x, y, z) ∨ f n c = -f 2 (x, y, z)) ∧
      ∃ s0 : ℤ × ℤ, section3 f 0 = APFOne.TilingUnderH.tubeArray s0 ∧
        (∀ a b z' : ℤ, f 2 (s0.1 + 2 * a, s0.2 + 2 * b, z') =
          if (a + b) % 2 = 0 then f 2 (s0.1, s0.2, 0) else f 2 (s0.1 + 2, s0.2, 0)) ∧
        (f 2 (s0.1 + 2, s0.2, 0) = f 2 (s0.1, s0.2, 0) ∨ f 2 (s0.1 + 2, s0.2, 0) = -f 2 (s0.1, s0.2, 0)) := by
  have ht : ∀ p, (loopSquaresAt f p).Nonempty := by
    intro p
    obtain ⟨c, hc, hcc⟩ :=
      a_place_seeing_its_unit_through_its_four_loop_tables_is_a_corner_of_a_loop_square_across_the_third_axis
        L f hf p (hsee p)
    exact ⟨(2, c), hc, hcc⟩
  have hK :=
    (under_every_place_alike_with_a_loop_square_at_every_place_A2s_price_is_the_same_at_every_place_at_least_a_quarter_and_a_quarter_just_where_K_holds
      f hH ht).2.2.mp hcheap
  obtain ⟨⟨x, y, z⟩, hc, -⟩ :=
    a_place_seeing_its_unit_through_its_four_loop_tables_is_a_corner_of_a_loop_square_across_the_third_axis
      L f hf (0, 0, 0) (hsee _)
  have hT :=
    APFOne.TheHandOfAPlace.in_space_K_closure_every_place_alike_and_a_loop_square_across_the_third_axis_whose_corner_sees_its_unit_give_the_tube_array_in_every_section
      L f hf hK hC hH x y z hc (hsee (x, y, z))
  exact ⟨hK, hT.1, hT.2.1, ⟨x, y, z, hT.2.2.2, hT.2.2.1⟩,
    one_hand_for_the_world_or_the_checkerboard f hK hC hH x y z hT.2.2.2⟩

end APFOne.TubesInSpace

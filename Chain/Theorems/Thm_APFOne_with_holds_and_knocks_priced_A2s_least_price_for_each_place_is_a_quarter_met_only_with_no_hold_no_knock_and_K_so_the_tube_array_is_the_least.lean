/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-08; not gated, not reviewed)
name: APFOne_with_holds_and_knocks_priced_A2s_least_price_for_each_place_is_a_quarter_met_only_with_no_hold_no_knock_and_K_so_the_tube_array_is_the_least
title: With standing holds and the occupant's knocks priced beside the loop squares, as call 53 (a) prices them, and every place alike keeping which places hold: standing holds are all or none; A2's price is at least a quarter at every place where the unit is had by a loop, a hold or a knock; and it is a quarter at every place just where K holds with no hold and no knock. The tube form meets it. So, with closure and the unit at every place, the least price leaves no hold and no knock, and gives K, no tube across, the tube array in every section, an odd count and one hand or the checkerboard
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 17:32 Pacific: "53 (a). 50 yes. 52 yes once 504 is
 typed" (record 138), on the TEE_UP of call 53 of 17:26 (its call 52: row 504 is the price comparison of loop
 squares, standing holds and one-off knocks, each priced as call 53 (a) prices it). Row 502 (the loop squares at
 a place, A2's price, K, the chain), row 501 (a place sees its unit through its four loop tables), row 503 (through
 flat links no hand without the occupant's knock), row 500 (every place alike, the tube form).
status: PROVED as stated, about the flux on the squares of the grid, holds as a set of places, and knocks counted
 for each place. Nothing is derived from the inputs.
statement: in words.
 1. If every place alike keeps which places hold, then no place holds or every place holds.
 2. Every place alike keeping which places hold is every place alike.
 3. A place's price is a quarter just where it has one loop square, does not hold, and uses no knock.
 4. With a loop square, a hold or a knock at a place, its price is at least a quarter.
 5. So, with the flux across the third axis the links' loop counts, every place alike keeping which places hold,
    and the unit at every place had through its four loop tables, a standing hold or a knock: the price is at
    least a quarter at every place, and a quarter at every place just where K holds with no hold and no knock.
 6. The tube form, with no hold and no knock, is every place alike keeping which places hold, and its price is a
    quarter at every place.
 7. So, with closure, the least price at every place leaves no hold and no knock and gives K, no tube across the
    first two axes, the tube array in every section the same at every height, an odd count with every count it or
    its reverse, and one hand for the world or the checkerboard.
note: The readings, all named in call 53 (a) as ruled: a one-off knock of the occupant costs at least one record at
 each reading that uses it (records 114 and 122, 21 November 05:07 with 05:37's record, and 06:10); a standing
 hold costs one record for its place, and runs free (21 November 05:07 and 05:37); a loop square costs one record
 shared among its four corners (record 135 (c)); record 135 (b) keeps which places hold; A2's price is compared
 for each place. That the unit is had only through loops, holds or knocks is row 503 for flat links (no hand from
 ticks and the common knock), with row 501 for links. The checkerboard is ruled out by call 49 with row 499. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_EveryPlaceAlikeKeepingWhichPlacesHoldAndA2sPriceForEachPlaceWithStandingHoldsAndKnocksBesideTheLoopSquares
import Theorems.Thm_APFOne_under_every_place_alike_every_place_is_a_corner_of_the_same_number_of_loop_squares_so_with_the_target_A2s_least_price_is_a_quarter_met_just_where_K_holds

set_option autoImplicit false

namespace APFOne.TubesInSpace

theorem every_place_alike_keeping_which_places_hold_makes_them_all_or_none (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4)
    (holds : Set (ℤ × ℤ × ℤ)) (hH : H3h f holds) : holds = ∅ ∨ holds = Set.univ := by
  by_cases hne : holds.Nonempty
  · right
    obtain ⟨x, hx⟩ := hne
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨r, t, -, hk, e⟩ := hH x q
    rw [← e]
    exact (hk x).mp hx
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hne

theorem every_place_alike_keeping_which_places_hold_is_every_place_alike (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4)
    (holds : Set (ℤ × ℤ × ℤ)) (hH : H3h f holds) : H3 f := by
  intro p q
  obtain ⟨r, t, hk, -, e⟩ := hH p q
  exact ⟨r, t, hk, e⟩

theorem pricePerPlace_nonneg (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) (p : ℤ × ℤ × ℤ) : 0 ≤ pricePerPlace f p := by
  unfold pricePerPlace
  positivity

theorem the_price_of_a_place_is_a_quarter_just_where_it_has_one_loop_square_no_hold_and_no_knock
    (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) (holds : Set (ℤ × ℤ × ℤ)) (kn : ℤ × ℤ × ℤ → ℕ) (p : ℤ × ℤ × ℤ) :
    priceAll f holds kn p = 1 / 4 ↔ (loopSquaresAt f p).ncard = 1 ∧ p ∉ holds ∧ kn p = 0 := by
  unfold priceAll pricePerPlace
  by_cases hp : p ∈ holds
  · rw [Set.indicator_of_mem hp]
    constructor
    · intro h
      have h1 : (0 : ℚ) ≤ ((loopSquaresAt f p).ncard : ℚ) := by positivity
      have h2 : (0 : ℚ) ≤ (kn p : ℚ) := by positivity
      linarith
    · rintro ⟨-, h, -⟩; exact absurd hp h
  · rw [Set.indicator_of_notMem hp]
    constructor
    · intro h
      have h' : ((loopSquaresAt f p).ncard : ℚ) + 4 * (kn p : ℚ) = 1 := by linarith
      have h'' : (loopSquaresAt f p).ncard + 4 * kn p = 1 := by exact_mod_cast h'
      refine ⟨by omega, hp, by omega⟩
    · rintro ⟨h1, -, h3⟩
      rw [h1, h3]; norm_num

theorem with_a_loop_square_a_hold_or_a_knock_at_a_place_its_price_is_at_least_a_quarter
    (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) (holds : Set (ℤ × ℤ × ℤ)) (kn : ℤ × ℤ × ℤ → ℕ) (p : ℤ × ℤ × ℤ)
    (h : (loopSquaresAt f p).Nonempty ∨ p ∈ holds ∨ 1 ≤ kn p) : 1 / 4 ≤ priceAll f holds kn p := by
  have hind : 0 ≤ holds.indicator (fun _ => (1 : ℚ)) p := Set.indicator_nonneg (fun _ _ => zero_le_one) p
  have hkn : (0 : ℚ) ≤ (kn p : ℚ) := by positivity
  have hpp := pricePerPlace_nonneg f p
  unfold priceAll
  rcases h with h | h | h
  · have := a_loop_square_at_a_place_puts_the_price_there_at_a_quarter_or_more f p h
    linarith
  · rw [Set.indicator_of_mem h]; linarith
  · have : (1 : ℚ) ≤ (kn p : ℚ) := by exact_mod_cast h
    linarith

theorem with_holds_and_knocks_priced_A2s_price_is_at_least_a_quarter_everywhere_and_a_quarter_everywhere_just_where_K_holds_with_no_hold_and_no_knock
    (L : Fin 3 → APFPaper6.TurnRule3.V3 → ZMod 4) (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4)
    (hf : ∀ c : ℤ × ℤ × ℤ, f 2 c = APFOne.TheHandOfAPlace.loopXY L ⟨c.1, c.2.1, c.2.2⟩)
    (holds : Set (ℤ × ℤ × ℤ)) (kn : ℤ × ℤ × ℤ → ℕ) (hH : H3h f holds)
    (htgt : ∀ p : ℤ × ℤ × ℤ,
      APFOne.TheHandOfAPlace.seesTheUnit L ⟨p.1, p.2.1, p.2.2⟩ ∨ holds.Nonempty ∨ 1 ≤ kn p) :
    (∀ p, 1 / 4 ≤ priceAll f holds kn p) ∧
      ((∀ p, priceAll f holds kn p = 1 / 4) ↔ K3 f ∧ holds = ∅ ∧ ∀ p, kn p = 0) := by
  constructor
  · intro p
    apply with_a_loop_square_a_hold_or_a_knock_at_a_place_its_price_is_at_least_a_quarter
    rcases htgt p with h | h | h
    · obtain ⟨c, hc, hcc⟩ :=
        a_place_seeing_its_unit_through_its_four_loop_tables_is_a_corner_of_a_loop_square_across_the_third_axis
          L f hf p h
      exact Or.inl ⟨(2, c), hc, hcc⟩
    · rcases every_place_alike_keeping_which_places_hold_makes_them_all_or_none f holds hH with e | e
      · rw [e] at h; exact absurd h Set.not_nonempty_empty
      · exact Or.inr (Or.inl (by rw [e]; trivial))
    · exact Or.inr (Or.inr h)
  · constructor
    · intro h
      have hq := fun p =>
        (the_price_of_a_place_is_a_quarter_just_where_it_has_one_loop_square_no_hold_and_no_knock f holds kn p).mp (h p)
      refine ⟨(K_is_one_loop_square_at_every_place f).mpr (fun p => (hq p).1), ?_, fun p => (hq p).2.2⟩
      exact Set.eq_empty_iff_forall_notMem.mpr (fun p => (hq p).2.1)
    · rintro ⟨hK, he, hk⟩ p
      apply (the_price_of_a_place_is_a_quarter_just_where_it_has_one_loop_square_no_hold_and_no_knock f holds kn p).mpr
      refine ⟨(K_is_one_loop_square_at_every_place f).mp hK p, ?_, hk p⟩
      rw [he]; exact Set.notMem_empty p

theorem the_tube_form_with_no_hold_and_no_knock_is_every_place_alike_and_its_price_is_a_quarter_everywhere :
    H3h tubeFlux ∅ ∧ ∀ p, priceAll tubeFlux ∅ (fun _ => 0) p = 1 / 4 := by
  refine ⟨fun p q => ?_, fun p => ?_⟩
  · obtain ⟨r, t, hk, e⟩ := the_tube_form_meets_H3 p q
    exact ⟨r, t, hk, fun x => by simp, e⟩
  · apply (the_price_of_a_place_is_a_quarter_just_where_it_has_one_loop_square_no_hold_and_no_knock _ _ _ p).mpr
    exact ⟨(K_is_one_loop_square_at_every_place tubeFlux).mp the_tube_form_meets_K3 p, Set.notMem_empty p, rfl⟩

theorem in_space_every_place_alike_closure_the_unit_at_every_place_by_loops_holds_or_knocks_and_A2s_least_price_give_no_hold_no_knock_K_and_the_tube_array
    (L : Fin 3 → APFPaper6.TurnRule3.V3 → ZMod 4) (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4)
    (hf : ∀ c : ℤ × ℤ × ℤ, f 2 c = APFOne.TheHandOfAPlace.loopXY L ⟨c.1, c.2.1, c.2.2⟩)
    (holds : Set (ℤ × ℤ × ℤ)) (kn : ℤ × ℤ × ℤ → ℕ) (hH : H3h f holds) (hC : closure f)
    (htgt : ∀ p : ℤ × ℤ × ℤ,
      APFOne.TheHandOfAPlace.seesTheUnit L ⟨p.1, p.2.1, p.2.2⟩ ∨ holds.Nonempty ∨ 1 ≤ kn p)
    (hleast : ∀ p, priceAll f holds kn p = 1 / 4) :
    holds = ∅ ∧ (∀ p, kn p = 0) ∧ K3 f ∧ (∀ c, f 0 c = 0 ∧ f 1 c = 0) ∧
      (∃ s0, ∀ z', section3 f z' = APFOne.TilingUnderH.tubeArray s0) ∧
      (∃ x y z : ℤ, (f 2 (x, y, z) = 1 ∨ f 2 (x, y, z) = 3) ∧
        ∀ n c, f n c ≠ 0 → f n c = f 2 (x, y, z) ∨ f n c = -f 2 (x, y, z)) ∧
      ∃ s0 : ℤ × ℤ, section3 f 0 = APFOne.TilingUnderH.tubeArray s0 ∧
        (∀ a b z' : ℤ, f 2 (s0.1 + 2 * a, s0.2 + 2 * b, z') =
          if (a + b) % 2 = 0 then f 2 (s0.1, s0.2, 0) else f 2 (s0.1 + 2, s0.2, 0)) ∧
        (f 2 (s0.1 + 2, s0.2, 0) = f 2 (s0.1, s0.2, 0) ∨ f 2 (s0.1 + 2, s0.2, 0) = -f 2 (s0.1, s0.2, 0)) := by
  obtain ⟨-, hiff⟩ :=
    with_holds_and_knocks_priced_A2s_price_is_at_least_a_quarter_everywhere_and_a_quarter_everywhere_just_where_K_holds_with_no_hold_and_no_knock
      L f hf holds kn hH htgt
  obtain ⟨hK, he, hk⟩ := hiff.mp hleast
  have hsee : ∀ p : ℤ × ℤ × ℤ, APFOne.TheHandOfAPlace.seesTheUnit L ⟨p.1, p.2.1, p.2.2⟩ := by
    intro p
    rcases htgt p with h | h | h
    · exact h
    · rw [he] at h; exact absurd h Set.not_nonempty_empty
    · rw [hk p] at h; exact absurd h (by norm_num)
  have hcheap : ∃ p, pricePerPlace f p = 1 / 4 :=
    ⟨(0, 0, 0), (the_price_at_a_place_is_a_quarter_just_where_it_has_one_loop_square f _).mpr
      ((K_is_one_loop_square_at_every_place f).mp hK _)⟩
  have hc :=
    in_space_every_place_alike_closure_the_target_at_every_place_and_A2s_least_price_give_K_and_the_tube_array_in_every_section
      L f hf (every_place_alike_keeping_which_places_hold_is_every_place_alike f holds hH) hC hsee hcheap
  exact ⟨he, hk, hc⟩

end APFOne.TubesInSpace

/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_where_every_place_sees_a_turned_square_A2s_least_price_at_epsilon_each_is_met_just_where_every_place_has_one_so_K_comes_from_least_price_without_every_place_alike
title: On any finite world where each square has four corners, the counts at the places add to four for each
 turned square. So where every place sees a turned square there are at least a quarter as many turned squares as
 places, and exactly a quarter just when every place has one. So A2's least price, epsilon a turned square, is met
 just where K holds, with no every place alike. In one period of the grid the tube form's squares meet it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 08:57 Pacific: "yes", to this seat's question of 08:56:
 try to derive "exactly one per place" (S4) from the least-price argument, and take in the Seeker's 139 files for
 intake checks. The Seeker's MSG 139 found that S1 to S3 do not select the squares, and named row 502's visibility
 and least-price hypotheses as the route to S4, to be derived separately. Drawn on: record 135 (c) (A2's price,
 one record for each loop square); B06 (epsilon a record); record 106 (A2 realizes the cheapest); row 501 (a place
 sees its unit where an odd count of turned squares meets it); row 502 (the same least price, there under every
 place alike); the author's "remember epsilon" (08:36).
status: PROVED as stated, about SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words.
 1. The counts of turned squares at the places add to four times the number of turned squares.
 2. Where every place sees a turned square, the places are at most four times the turned squares.
 3. And they are exactly four times as many just when every place has exactly one (K).
 4. So four times the price is at least epsilon times the number of places.
 5. A2's least price: if every place sees a turned square under T, and T' has one at every place, then T' costs
    no more than T, and T costs the same just when T also has one at every place.
 6. In one period of the grid, side two: every square has four corners; the tube form's squares put one at every
    place; every square with normal along the third axis puts four at every place; the first costs 2 epsilon and
    the second 8 epsilon.
note: The reading. Row 502 had A2's least price met just where K holds, under every place alike (H). Statements 1
 to 5 need no H: on any finite world (one period of a periodic pattern) the price is counted once for the whole,
 each turned square at its epsilon, and double counting does the rest. So, with every place seeing a turned square
 (row 501's target) and A2's cheapest (record 106), each place lies on exactly one turned square: S4's "exactly
 one", from least price at epsilon each. That answers the Seeker's 139 on the count of squares at a place.
 What it does not do.
 - It does not fix the arrangement: one per place still allows shifted rows and other normals. Row 500's K
   closure with every place alike gives the tube array.
 - It does not fix the sense of the turn. Pass 604 and the strip's same sense do that.
 - It does not derive that every place must see a turned square, nor A2's price of one record a square; those
   are row 501's target and record 135 (c).
 - Comparing prices per period is a reading of A2 on an infinite grid.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheTurnedSquaresAtAPlaceA2sPriceAtEpsilonEachEveryPlaceSeeingATurnedSquareOneAtEveryPlaceAndOnePeriodOfTheGridWithTheTubeSquares

set_option autoImplicit false

namespace APFOccupant.LeastPrice

variable {P Q : Type*} [Fintype P] [DecidableEq P]

theorem the_counts_at_the_places_add_to_four_for_each_turned_square (corners : Q → Finset P)
    (h4 : ∀ q, (corners q).card = 4) (T : Finset Q) :
    ∑ p, countAt corners T p = 4 * T.card := by
  simp only [countAt, Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [← Finset.card_filter]
  have : ∀ q ∈ T, (Finset.univ.filter (fun p => p ∈ corners q)).card = 4 := by
    intro q _
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, h4]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]

theorem where_every_place_sees_a_turned_square_there_are_at_least_a_quarter_as_many (corners : Q → Finset P)
    (h4 : ∀ q, (corners q).card = 4) (T : Finset Q) (hs : EveryPlaceSees corners T) :
    Fintype.card P ≤ 4 * T.card := by
  rw [← the_counts_at_the_places_add_to_four_for_each_turned_square corners h4 T, ← Finset.card_univ, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun p _ => hs p

theorem a_quarter_as_many_just_when_one_at_every_place (corners : Q → Finset P)
    (h4 : ∀ q, (corners q).card = 4) (T : Finset Q) (hs : EveryPlaceSees corners T) :
    4 * T.card = Fintype.card P ↔ OneAtEveryPlace corners T := by
  rw [← the_counts_at_the_places_add_to_four_for_each_turned_square corners h4 T, ← Finset.card_univ, Finset.card_eq_sum_ones]
  constructor
  · intro h p
    have := (Finset.sum_eq_sum_iff_of_le (fun p _ => hs p)).mp h.symm p (Finset.mem_univ p)
    omega
  · intro h
    exact Finset.sum_congr rfl fun p _ => h p

theorem the_price_is_at_least_epsilon_for_a_quarter_of_the_places (ε : ℕ) (corners : Q → Finset P)
    (h4 : ∀ q, (corners q).card = 4) (T : Finset Q) (hs : EveryPlaceSees corners T) :
    ε * Fintype.card P ≤ 4 * price ε T := by
  unfold price
  have := where_every_place_sees_a_turned_square_there_are_at_least_a_quarter_as_many corners h4 T hs
  calc ε * Fintype.card P ≤ ε * (4 * T.card) := Nat.mul_le_mul_left ε this
    _ = 4 * (ε * T.card) := by ring

theorem A2s_least_price_is_met_just_where_every_place_has_one_turned_square (ε : ℕ) (hε : 0 < ε)
    (corners : Q → Finset P) (h4 : ∀ q, (corners q).card = 4) (T T' : Finset Q)
    (hs : EveryPlaceSees corners T) (hK : OneAtEveryPlace corners T') :
    price ε T' ≤ price ε T ∧ (price ε T = price ε T' ↔ OneAtEveryPlace corners T) := by
  have hs' : EveryPlaceSees corners T' := fun p => (hK p).ge
  have e' := (a_quarter_as_many_just_when_one_at_every_place corners h4 T' hs').mpr hK
  have le := where_every_place_sees_a_turned_square_there_are_at_least_a_quarter_as_many corners h4 T hs
  unfold price
  refine ⟨Nat.mul_le_mul_left ε (by omega), ?_⟩
  rw [← a_quarter_as_many_just_when_one_at_every_place corners h4 T hs]
  constructor
  · intro h
    have := Nat.eq_of_mul_eq_mul_left hε h
    omega
  · intro h
    congr 1
    omega

theorem every_square_of_the_period_has_four_corners : ∀ q, (corners2 q).card = 4 := by decide

theorem the_tube_forms_squares_put_one_at_every_place : OneAtEveryPlace corners2 tubeSquares2 := by
  unfold OneAtEveryPlace
  decide

theorem every_third_axis_square_turned_puts_four_at_every_place :
    ∀ p, countAt corners2 everyThirdAxisSquare2 p = 4 := by decide

theorem so_the_tube_forms_squares_are_A2s_cheapest_and_every_third_axis_square_costs_four_times_as_much
    (ε : ℕ) : price ε tubeSquares2 = 2 * ε ∧ price ε everyThirdAxisSquare2 = 8 * ε := by
  constructor
  · simp only [price]; rw [show tubeSquares2.card = 2 by decide]; ring
  · simp only [price]; rw [show everyThirdAxisSquare2.card = 8 by decide]; ring

end APFOccupant.LeastPrice

/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_the_round_about_one_turned_square_with_one_at_every_place_gives_the_tube_array_twice_round_does_not_and_least_price_cannot_tell_the_tube_array_from_the_sheared_tiling
title: The round about one turned square, with one at every place, gives the tube array; twice round does not;
 and least price cannot tell the tube array from the sheared tiling
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 09:04 Pacific: "tube array". Pass 608 gave K from A2's
 least price at epsilon each without every place alike; it left the arrangement to row 500, which uses every place
 alike (H). Rows 495 and 496 use H only to get quarter turns: about every loop square in the plane, about one line
 in space. This file asks how few are needed.
status: SUPPLIED hypotheses, named in each statement: K (pass 608's least price gives it on any finite world);
 closure (row 490); and the round about one turned square, which is S's round read in space at one loop, a
 reading not ruled. Every place alike is not used.
statement:
 1. Beside a turned square along the first axis lies the next square in line, or the two squares half a step off.
 2. Three squares of a two-by-two block of the array give the fourth.
 3. The round about (a, b) takes (a + u, b + v) to (a - v, b + u).
 4. Under K, the round about one turned square makes the line of squares through it along the first axis: where
    the line first breaks, the column beyond it is half a step off all the way up and down, and the round carries
    its foot onto a square that shares a corner with its head.
 5. So every square two steps along either axis, any number of times, is turned.
 6. **Under K, the round about one turned square gives the tube array through it.** Every place alike is not used.
 7. The tube array meets K and is kept by the round about any of its squares.
 8. Under K, every place alike gives the round about every turned square: one is enough.
 9. The sheared tiling meets K and is no tube array. Twice round about one of its squares keeps it; the round
    about any of its squares does not.
 10. In one period of side four, the tube array's squares and the sheared tiling's squares each put one at every
    place, cost 4 epsilon, and are A2's least: least price cannot tell them apart.
 11. In space, under K and closure, the round about one turned square across the third axis gives row 496's ends
    without H in the section: every tube along the third axis, and every section the tube array through it.
note: Statement 9 shows the round's part is not twice round's: the half turn keeps a tiling that is no tube array.
 Statement 10 shows the arrangement does not come from price: every pattern with one at every place costs the same.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheRoundAboutOneTurnedSquareTwiceRoundTheShearedTilingAndOnePeriodOfSideFourWithTheTubeSquaresAndTheShearedSquares
import Theorems.Thm_APFOccupant_where_every_place_sees_a_turned_square_A2s_least_price_at_epsilon_each_is_met_just_where_every_place_has_one_so_K_comes_from_least_price_without_every_place_alike
import Theorems.Thm_APFOne_in_the_plane_K_and_H_hold_exactly_for_the_tube_array_one_loop_square_in_every_two_by_two_cell_so_A2_with_the_unit_and_every_place_alike_gives_the_tube_form
import Theorems.Thm_APFOne_in_space_K_and_closure_make_straight_tubes_a_quarter_turn_about_one_keeps_every_tube_one_way_and_with_H_in_the_section_the_tubes_are_the_tube_form
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFOccupant.OneRound

open APFOne.TilingUnderH

theorem mem_of_eq {S : Set (ℤ × ℤ)} {p q p' q' : ℤ} (h : (p, q) ∈ S) (e1 : p = p') (e2 : q = q') :
    (p', q') ∈ S := by
  subst e1; subst e2; exact h

/-- 1. Beside a turned square along the first axis: the next square in line, or the two half a step off. -/
theorem beside (S : Set (ℤ × ℤ)) (hK : K S) (a b : ℤ) (hs : (a, b) ∈ S) :
    (a + 2, b) ∈ S ∨ ((a + 2, b - 1) ∈ S ∧ (a + 2, b + 1) ∈ S) := by
  obtain ⟨⟨x, y⟩, ⟨h1, c1⟩, -⟩ := hK (a + 2, b)
  obtain ⟨⟨x', y'⟩, ⟨h2, c2⟩, -⟩ := hK (a + 2, b + 1)
  simp only [corner] at c1 c2
  have hx : x = a + 2 := by
    by_contra hne
    have e := one_square S hK (v := (a + 1, b)) h1 hs (by simp only [corner]; omega)
      (by simp only [corner]; omega)
    simp only [Prod.mk.injEq] at e; omega
  have hx' : x' = a + 2 := by
    by_contra hne
    have e := one_square S hK (v := (a + 1, b + 1)) h2 hs (by simp only [corner]; omega)
      (by simp only [corner]; omega)
    simp only [Prod.mk.injEq] at e; omega
  subst hx; subst hx'
  rcases (show y = b - 1 ∨ y = b by omega) with rfl | rfl
  · rcases (show y' = b ∨ y' = b + 1 by omega) with rfl | rfl
    · exact Or.inl h2
    · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl h1

/-- 2. Three squares of a two-by-two block of the array give the fourth. -/
theorem fill (S : Set (ℤ × ℤ)) (hK : K S) (a b : ℤ) (h00 : (a, b) ∈ S) (h10 : (a + 2, b) ∈ S)
    (h01 : (a, b + 2) ∈ S) : (a + 2, b + 2) ∈ S := by
  obtain ⟨⟨x, y⟩, ⟨h1, c1⟩, -⟩ := hK (a + 2, b + 2)
  simp only [corner] at c1
  have hx : x = a + 2 := by
    by_contra hne
    rcases (show y = b + 1 ∨ y = b + 2 by omega) with rfl | rfl
    · have e := one_square S hK (v := (a + 1, b + 1)) h1 h00 (by simp only [corner]; omega)
        (by simp only [corner]; omega)
      simp only [Prod.mk.injEq] at e; omega
    · have e := one_square S hK (v := (a + 1, b + 2)) h1 h01 (by simp only [corner]; omega)
        (by simp only [corner]; omega)
      simp only [Prod.mk.injEq] at e; omega
  subst hx
  have hy : y = b + 2 := by
    by_contra hne
    have e := one_square S hK (v := (a + 2, b + 1)) h1 h10 (by simp only [corner]; omega)
      (by simp only [corner]; omega)
    simp only [Prod.mk.injEq] at e; omega
  subst hy; exact h1

/-- 3. The round about `(a, b)` takes `(a + u, b + v)` to `(a - v, b + u)`. -/
theorem round_at (a b u v : ℤ) : rotSq (a, b) (a + u, b + v) = (a - v, b + u) := by
  simp only [rotSq, Prod.mk.injEq]; constructor <;> ring

theorem round_mem {S : Set (ℤ × ℤ)} {a b : ℤ} (hR : KeptByTheRound S (a, b)) {u v : ℤ}
    (h : (a + u, b + v) ∈ S) : (a - v, b + u) ∈ S := by
  have := hR _ h; rwa [round_at] at this

theorem rot1 {S : Set (ℤ × ℤ)} {a b : ℤ} (hR : KeptByTheRound S (a, b)) {i j : ℤ}
    (h : (a + 2 * i, b + 2 * j) ∈ S) : (a + 2 * (-j), b + 2 * i) ∈ S :=
  mem_of_eq (round_mem hR h) (by ring) rfl

/-- Two lines of the array through a square, along both axes, fill the block between them. -/
theorem block_of_rays (S : Set (ℤ × ℤ)) (hK : K S) (a b : ℤ) (m : ℕ)
    (ray : ∀ k : ℕ, k ≤ m → (a + 2 * (k : ℤ), b) ∈ S)
    (yray : ∀ k : ℕ, k ≤ m → (a, b + 2 * (k : ℤ)) ∈ S) :
    ∀ j : ℕ, j ≤ m → ∀ k : ℕ, k ≤ m → (a + 2 * (k : ℤ), b + 2 * (j : ℤ)) ∈ S := by
  intro j
  induction j with
  | zero => intro _ k hk; exact mem_of_eq (ray k hk) rfl (by simp)
  | succ j ihj =>
    intro hj k
    induction k with
    | zero => intro _; exact mem_of_eq (yray (j + 1) hj) (by simp) rfl
    | succ k ihk =>
      intro hk
      have h := fill S hK (a + 2 * (k : ℤ)) (b + 2 * (j : ℤ)) (ihj (by omega) k (by omega))
        (mem_of_eq (ihj (by omega) (k + 1) hk) (by push_cast; ring) rfl)
        (mem_of_eq (ihk (by omega)) rfl (by push_cast; ring))
      exact mem_of_eq h (by push_cast; ring) (by push_cast; ring)

/-- 4. **Under K, the round about one turned square makes the line of squares through it along the first
axis.** Where the line first breaks, the column beyond it is half a step off all the way up and down, and the
round carries its foot onto a square sharing a corner with its head. -/
theorem the_ray (S : Set (ℤ × ℤ)) (hK : K S) (a b : ℤ) (h0 : (a, b) ∈ S) (hR : KeptByTheRound S (a, b)) :
    ∀ m : ℕ, ∀ i : ℕ, i ≤ m → (a + 2 * (i : ℤ), b) ∈ S := by
  intro m
  induction m with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact mem_of_eq h0 (by simp) rfl
  | succ m ih =>
    intro i hi
    rcases Nat.lt_or_ge i (m + 1) with hlt | hge
    · exact ih i (by omega)
    obtain rfl : i = m + 1 := by omega
    have yray : ∀ k : ℕ, k ≤ m → (a, b + 2 * (k : ℤ)) ∈ S := fun k hk =>
      mem_of_eq (rot1 hR (i := (k : ℤ)) (j := 0) (mem_of_eq (ih k hk) rfl (by ring))) (by ring) rfl
    have block := block_of_rays S hK a b m ih yray
    by_contra hnot
    rcases beside S hK (a + 2 * (m : ℤ)) b (ih m le_rfl) with hn | ⟨hdn, hup⟩
    · exact hnot (mem_of_eq hn (by push_cast; ring) rfl)
    have colUp : ∀ j : ℕ, j ≤ m → (a + 2 * (m : ℤ) + 2, b + 2 * (j : ℤ) + 1) ∈ S := by
      intro j
      induction j with
      | zero => intro _; exact mem_of_eq hup rfl (by simp)
      | succ j ihj =>
        intro hj
        have prev := ihj (by omega)
        rcases beside S hK (a + 2 * (m : ℤ)) (b + 2 * ((j + 1 : ℕ) : ℤ)) (block (j + 1) hj m le_rfl) with
          h | ⟨-, h⟩
        · have e := one_square S hK (v := (a + 2 * (m : ℤ) + 2, b + 2 * (j : ℤ) + 2)) h prev
            (by simp only [corner]; omega) (by simp only [corner]; omega)
          simp only [Prod.mk.injEq] at e; omega
        · exact mem_of_eq h rfl (by push_cast; ring)
    have colDn : ∀ j : ℕ, j ≤ m → (a + 2 * (m : ℤ) + 2, b - 2 * (j : ℤ) - 1) ∈ S := by
      intro j
      induction j with
      | zero => intro _; exact mem_of_eq hdn rfl (by simp)
      | succ j ihj =>
        intro hj
        have prev := ihj (by omega)
        have hb : (a + 2 * (m : ℤ), b - 2 * ((j + 1 : ℕ) : ℤ)) ∈ S := by
          have h4 := rot1 hR (rot1 hR (rot1 hR (block m le_rfl (j + 1) hj)))
          exact mem_of_eq h4 (by ring) (by ring)
        rcases beside S hK (a + 2 * (m : ℤ)) (b - 2 * ((j + 1 : ℕ) : ℤ)) hb with h | ⟨h, -⟩
        · have e := one_square S hK (v := (a + 2 * (m : ℤ) + 2, b - 2 * (j : ℤ) - 1)) h prev
            (by simp only [corner]; omega) (by simp only [corner]; omega)
          simp only [Prod.mk.injEq] at e; omega
        · exact mem_of_eq h rfl (by push_cast; ring)
    have top := colUp m le_rfl
    have rb := round_mem hR (u := 2 * (m : ℤ) + 2) (v := -2 * (m : ℤ) - 1)
      (mem_of_eq (colDn m le_rfl) (by ring) (by ring))
    have e := one_square S hK (v := (a + 2 * (m : ℤ) + 2, b + 2 * (m : ℤ) + 2)) rb top
      (by simp only [corner]; omega) (by simp only [corner]; omega)
    simp only [Prod.mk.injEq] at e; omega

/-- 5. So every square two steps along either axis, any number of times, is turned. -/
theorem the_lattice (S : Set (ℤ × ℤ)) (hK : K S) (a b : ℤ) (h0 : (a, b) ∈ S)
    (hR : KeptByTheRound S (a, b)) : ∀ i j : ℤ, (a + 2 * i, b + 2 * j) ∈ S := by
  have ray : ∀ k : ℕ, (a + 2 * (k : ℤ), b) ∈ S := fun k => the_ray S hK a b h0 hR k k le_rfl
  have yray : ∀ k : ℕ, (a, b + 2 * (k : ℤ)) ∈ S := fun k =>
    mem_of_eq (rot1 hR (i := (k : ℤ)) (j := 0) (mem_of_eq (ray k) rfl (by ring))) (by ring) rfl
  have quad : ∀ j k : ℕ, (a + 2 * (k : ℤ), b + 2 * (j : ℤ)) ∈ S := fun j k =>
    block_of_rays S hK a b (max j k) (fun k' _ => ray k') (fun k' _ => yray k') j (le_max_left _ _) k
      (le_max_right _ _)
  intro i j
  rcases (show 0 ≤ i ∨ i < 0 by omega) with hi | hi <;> rcases (show 0 ≤ j ∨ j < 0 by omega) with hj | hj
  · exact mem_of_eq (quad j.toNat i.toNat) (by omega) (by omega)
  · have h1 : (a + 2 * (-j), b + 2 * i) ∈ S := mem_of_eq (quad i.toNat (-j).toNat) (by omega) (by omega)
    exact mem_of_eq (rot1 hR (rot1 hR (rot1 hR h1))) (by ring) (by ring)
  · have h1 : (a + 2 * j, b + 2 * (-i)) ∈ S := mem_of_eq (quad (-i).toNat j.toNat) (by omega) (by omega)
    exact mem_of_eq (rot1 hR h1) (by ring) (by ring)
  · have h1 : (a + 2 * (-i), b + 2 * (-j)) ∈ S :=
      mem_of_eq (quad (-j).toNat (-i).toNat) (by omega) (by omega)
    exact mem_of_eq (rot1 hR (rot1 hR h1)) (by ring) (by ring)

/-- 6. **Under K, the round about one turned square gives the tube array through it.** -/
theorem the_round_about_one_turned_square_with_one_at_every_place_gives_the_tube_array
    (S : Set (ℤ × ℤ)) (hK : K S) (s0 : ℤ × ℤ) (h0 : s0 ∈ S) (hR : KeptByTheRound S s0) :
    S = tubeArray s0 := by
  obtain ⟨a, b⟩ := s0
  have L := the_lattice S hK a b h0 hR
  refine Set.ext fun s => ?_
  obtain ⟨p, q⟩ := s
  simp only [tubeArray, Set.mem_ofPred_eq]
  constructor
  · intro hs
    have e := one_square S hK (v := (p, q)) hs (L ((p - a) / 2) ((q - b) / 2))
      (by simp only [corner]; omega) (by simp only [corner]; omega)
    simp only [Prod.mk.injEq] at e
    omega
  · rintro ⟨h1, h2⟩
    exact mem_of_eq (L ((p - a) / 2) ((q - b) / 2)) (by omega) (by omega)

/-- 7. The tube array is kept by the round about any of its squares. -/
theorem the_tube_array_is_kept_by_the_round_about_any_of_its_squares (s0 s : ℤ × ℤ)
    (hs : s ∈ tubeArray s0) : KeptByTheRound (tubeArray s0) s := by
  intro t ht
  obtain ⟨a, b⟩ := s0
  obtain ⟨x, y⟩ := s
  obtain ⟨p, q⟩ := t
  simp only [tubeArray, Set.mem_ofPred_eq, rotSq] at hs ht ⊢
  omega

theorem the_tube_array_meets_K_and_the_round_about_any_of_its_squares (s0 : ℤ × ℤ) :
    K (tubeArray s0) ∧ ∀ s ∈ tubeArray s0, KeptByTheRound (tubeArray s0) s :=
  ⟨the_tube_array_meets_K s0, the_tube_array_is_kept_by_the_round_about_any_of_its_squares s0⟩

/-- 8. Under K, every place alike gives the round about every turned square. One is enough. -/
theorem every_place_alike_gives_the_round_about_every_turned_square (S : Set (ℤ × ℤ)) (hK : K S)
    (hH : H S) : ∀ s ∈ S, KeptByTheRound S s :=
  fun s hs => H_gives_the_quarter_turn S hK hH s hs

/-- 9a. The sheared tiling meets K. -/
theorem the_sheared_tiling_meets_K : K shearedTiling := by
  intro v
  obtain ⟨p, q⟩ := v
  refine ⟨(p - (p - (q - q % 2) / 2) % 2, q - q % 2), ⟨?_, ?_⟩, ?_⟩
  · simp only [shearedTiling, Set.mem_ofPred_eq]; omega
  · simp only [corner]; omega
  · rintro ⟨x, y⟩ ⟨h1, h2⟩
    simp only [shearedTiling, Set.mem_ofPred_eq] at h1
    simp only [corner] at h2
    simp only [Prod.mk.injEq]
    omega

/-- 9b. The sheared tiling is no tube array. -/
theorem the_sheared_tiling_is_no_tube_array (s0 : ℤ × ℤ) : shearedTiling ≠ tubeArray s0 := by
  intro h
  have h1 : ((0 : ℤ), (0 : ℤ)) ∈ shearedTiling := by
    simp only [shearedTiling, Set.mem_ofPred_eq]; omega
  have h2 : ((1 : ℤ), (2 : ℤ)) ∈ shearedTiling := by
    simp only [shearedTiling, Set.mem_ofPred_eq]; omega
  rw [h] at h1 h2
  obtain ⟨a, b⟩ := s0
  simp only [tubeArray, Set.mem_ofPred_eq] at h1 h2
  omega

/-- 9c. Twice round about one of its squares keeps the sheared tiling. -/
theorem twice_round_about_one_of_its_squares_keeps_the_sheared_tiling :
    ((0 : ℤ), (0 : ℤ)) ∈ shearedTiling ∧ KeptByTwiceRound shearedTiling (0, 0) := by
  refine ⟨by simp only [shearedTiling, Set.mem_ofPred_eq]; omega, ?_⟩
  rintro ⟨x, y⟩ h
  simp only [shearedTiling, Set.mem_ofPred_eq, rotSq] at h ⊢
  omega

/-- 9d. The round about any of its squares does not keep the sheared tiling. -/
theorem the_round_about_any_of_its_squares_does_not_keep_the_sheared_tiling (s : ℤ × ℤ)
    (hs : s ∈ shearedTiling) : ¬ KeptByTheRound shearedTiling s := fun hR =>
  the_sheared_tiling_is_no_tube_array s
    (the_round_about_one_turned_square_with_one_at_every_place_gives_the_tube_array shearedTiling
      the_sheared_tiling_meets_K s hs hR)

/-- 10a. In one period of side four every square has four corners. -/
theorem every_square_of_the_period_of_side_four_has_four_corners : ∀ s, (corners4 s).card = 4 := by
  decide

/-- 10b. The tube array's squares and the sheared tiling's each put one at every place. -/
theorem the_tube_squares_and_the_sheared_squares_each_put_one_at_every_place :
    LeastPrice.OneAtEveryPlace corners4 tube4 ∧ LeastPrice.OneAtEveryPlace corners4 sheared4 := by
  unfold LeastPrice.OneAtEveryPlace
  constructor <;> decide

/-- 10c. **Least price cannot tell them apart:** both cost 4 epsilon, and both are A2's least among all patterns
in which every place sees a turned square. -/
theorem so_least_price_cannot_tell_the_tube_array_from_the_sheared_tiling (ε : ℕ) (hε : 0 < ε)
    (T : Finset Place4) (hs : LeastPrice.EveryPlaceSees corners4 T) :
    LeastPrice.price ε tube4 ≤ LeastPrice.price ε T ∧ LeastPrice.price ε sheared4 ≤ LeastPrice.price ε T ∧
      LeastPrice.price ε tube4 = 4 * ε ∧ LeastPrice.price ε sheared4 = 4 * ε ∧ tube4 ≠ sheared4 := by
  obtain ⟨h1, h2⟩ := the_tube_squares_and_the_sheared_squares_each_put_one_at_every_place
  have c4 := every_square_of_the_period_of_side_four_has_four_corners
  refine ⟨(LeastPrice.A2s_least_price_is_met_just_where_every_place_has_one_turned_square ε hε corners4 c4 T
      tube4 hs h1).1,
    (LeastPrice.A2s_least_price_is_met_just_where_every_place_has_one_turned_square ε hε corners4 c4 T
      sheared4 hs h2).1, ?_, ?_, by decide⟩
  · simp only [LeastPrice.price]; rw [show tube4.card = 4 by decide]; ring
  · simp only [LeastPrice.price]; rw [show sheared4.card = 4 by decide]; ring

open APFOne.TubesInSpace in
/-- 11. **In space, under K and closure, the round about one turned square across the third axis gives every
tube along the third axis and every section the tube array through it.** Every place alike is not used. -/
theorem in_space_K_closure_and_the_round_about_one_turned_square_give_the_tube_array
    (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) (hK : K3 f) (hC : closure f) (a b c : ℤ)
    (h0 : f 2 (a, b, c) ≠ 0) (hT : turnKeeps a b f) :
    (∀ d, f 0 d = 0 ∧ f 1 d = 0) ∧ ∀ z, section3 f z = tubeArray (a, b) := by
  have hx := no_tube_across f hK hC a b hT
  have hS : section3 f 0 = tubeArray (a, b) := by
    apply the_round_about_one_turned_square_with_one_at_every_place_gives_the_tube_array
    · exact the_section_meets_K f hK hx 0
    · rw [← the_section_is_the_same_at_every_height f hK hC c]; exact h0
    · rintro ⟨s1, s2⟩ hs
      exact hT 2 (s1, s2, 0) hs
  exact ⟨hx, fun z => by rw [the_section_is_the_same_at_every_height f hK hC z, hS]⟩

end APFOccupant.OneRound

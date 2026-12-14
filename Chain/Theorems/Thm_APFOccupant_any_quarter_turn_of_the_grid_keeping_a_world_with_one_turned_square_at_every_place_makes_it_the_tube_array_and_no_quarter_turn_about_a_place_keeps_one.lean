/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_any_quarter_turn_of_the_grid_keeping_a_world_with_one_turned_square_at_every_place_makes_it_the_tube_array_and_no_quarter_turn_about_a_place_keeps_one
title: Any quarter turn of the grid that keeps a world with one turned square at every place makes it the tube
 array; and no quarter turn about a place keeps one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 09:29 Pacific: "quarter turn extension - yes...", to
 this seat's offer of 09:27: extend pass 609 from the round about a turned square to any quarter turn of the grid.
 Pass 609 (the round about one turned square, with K, gives the tube array); row 495 (keeps, onSquare, onPlace,
 corner_on, the quarter turns of the grid with a move); row 496 (in space, a quarter turn about one line along
 the third axis keeps every tube one way).
status: SUPPLIED hypotheses, named in each statement: K, and that some quarter turn of the grid, with a move, keeps
 the world. Which centre it turns about is not supplied. Every place alike is not used. No new definitions.
statement:
 1. The round about a centre a whole or half lattice step from the turned square (a, b), written with delta 0 or 1,
    takes the array square (a + 2i, b + 2j) to (a + 2(-delta - j), b + 2i).
 2. Under K, such a round makes the line of squares along the first axis through (a, b), and then every square two
    steps along either axis, any number of times. The argument is pass 609's: where the line first breaks, the
    column beyond it is half a step off up and down, and the round carries its foot onto a square sharing a corner
    with its head.
 3. Under K, if the round about a square keeps the world and that square is not turned, the square diagonally above
    it is turned, and the round is one about a centre half a lattice step from it.
 4. **Under K, the round about any square of the grid that keeps the world makes it a tube array.**
 5. A quarter turn of the grid with a move turns about a place when its move's two parts add to an even number, and
    about a square's centre when they add to an odd one; there it is the round about that square.
 6. **No quarter turn about a place keeps a world with one turned square at every place:** the place's one square
    would go to itself, and a quarter turn about its corner moves it.
 7. The reverse quarter turn, with a move, is the quarter turn with another move.
 8. **Under K, any quarter turn of the grid, with any move, that keeps the world makes it a tube array.**
 9. The tube array is kept by a quarter turn of the grid with a move.
 10. In space, under K and closure, a quarter turn about any line along the third axis through a square's centre,
    turned or not, gives every tube along the third axis and every section one tube array.
note: The centre of the turn is not supplied: it is found, and it is a turned square's centre or the centre of a
 square between four turned ones. The premise left is that the world is kept by some quarter turn.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_the_round_about_one_turned_square_with_one_at_every_place_gives_the_tube_array_twice_round_does_not_and_least_price_cannot_tell_the_tube_array_from_the_sheared_tiling
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFOccupant.OneRound

open APFOne.TilingUnderH

/-- 1. The round about a centre `δ` half lattice steps from `(a, b)`, on the array. -/
theorem rotg {S : Set (ℤ × ℤ)} {a b : ℤ} {δ : ℕ}
    (hρ : ∀ u v : ℤ, (a + u, b + v) ∈ S → (a - 2 * (δ : ℤ) - v, b + u) ∈ S) {i j : ℤ}
    (h : (a + 2 * i, b + 2 * j) ∈ S) : (a + 2 * (-(δ : ℤ) - j), b + 2 * i) ∈ S :=
  mem_of_eq (hρ _ _ h) (by ring) rfl

/-- The line along the second axis from the line along the first. -/
theorem yray_of_ray (S : Set (ℤ × ℤ)) (hK : K S) (a b : ℤ) (δ : ℕ) (hδ : δ ≤ 1) (h0 : (a, b) ∈ S)
    (hρ : ∀ u v : ℤ, (a + u, b + v) ∈ S → (a - 2 * (δ : ℤ) - v, b + u) ∈ S) (m : ℕ)
    (ray : ∀ k : ℕ, k ≤ m → (a + 2 * (k : ℤ), b) ∈ S) :
    ∀ k : ℕ, k ≤ m → (a, b + 2 * (k : ℤ)) ∈ S := by
  have across : ∀ k : ℕ, k ≤ m → (a + 2 * (-(δ : ℤ)), b + 2 * (k : ℤ)) ∈ S := fun k hk =>
    mem_of_eq (rotg hρ (i := (k : ℤ)) (j := 0) (mem_of_eq (ray k hk) rfl (by ring))) (by ring) rfl
  rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl
  · intro k hk
    exact mem_of_eq (across k hk) (by simp) rfl
  · intro k
    induction k with
    | zero => intro _; exact mem_of_eq h0 rfl (by simp)
    | succ k ihk =>
      intro hk
      have h := fill S hK (a - 2) (b + 2 * (k : ℤ))
        (mem_of_eq (across k (by omega)) (by push_cast; ring) rfl)
        (mem_of_eq (ihk (by omega)) (by ring) rfl)
        (mem_of_eq (across (k + 1) hk) (by push_cast; ring) (by push_cast; ring))
      exact mem_of_eq h (by ring) (by push_cast; ring)

/-- 2a. **Under K, the round about a centre a whole or half lattice step from a turned square makes the line of
squares through it along the first axis.** -/
theorem the_ray_g (S : Set (ℤ × ℤ)) (hK : K S) (a b : ℤ) (δ : ℕ) (hδ : δ ≤ 1) (h0 : (a, b) ∈ S)
    (hρ : ∀ u v : ℤ, (a + u, b + v) ∈ S → (a - 2 * (δ : ℤ) - v, b + u) ∈ S) :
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
    have yray := yray_of_ray S hK a b δ hδ h0 hρ m ih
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
    have below : ∀ k : ℕ, k ≤ m → (a + 2 * (m : ℤ), b - 2 * (δ : ℤ) - 2 * (k : ℤ)) ∈ S := fun k hk =>
      mem_of_eq (rotg hρ (rotg hρ (rotg hρ (block m le_rfl k hk)))) (by ring) (by ring)
    have colDn : ∀ j : ℕ, j ≤ m + δ → (a + 2 * (m : ℤ) + 2, b - 2 * (j : ℤ) - 1) ∈ S := by
      intro j
      induction j with
      | zero => intro _; exact mem_of_eq hdn rfl (by simp)
      | succ j ihj =>
        intro hj
        have prev := ihj (by omega)
        have hb : (a + 2 * (m : ℤ), b - 2 * ((j + 1 : ℕ) : ℤ)) ∈ S :=
          mem_of_eq (below (j + 1 - δ) (by omega)) rfl (by omega)
        rcases beside S hK (a + 2 * (m : ℤ)) (b - 2 * ((j + 1 : ℕ) : ℤ)) hb with h | ⟨h, -⟩
        · have e := one_square S hK (v := (a + 2 * (m : ℤ) + 2, b - 2 * (j : ℤ) - 1)) h prev
            (by simp only [corner]; omega) (by simp only [corner]; omega)
          simp only [Prod.mk.injEq] at e; omega
        · exact mem_of_eq h rfl (by push_cast; ring)
    have top := colUp m le_rfl
    have rb := hρ (2 * (m : ℤ) + 2) (-2 * ((m + δ : ℕ) : ℤ) - 1)
      (mem_of_eq (colDn (m + δ) le_rfl) (by ring) (by ring))
    have e := one_square S hK (v := (a + 2 * (m : ℤ) + 2, b + 2 * (m : ℤ) + 2)) rb top
      (by simp only [corner]; omega) (by simp only [corner]; omega)
    simp only [Prod.mk.injEq] at e; omega

/-- 2b. So every square an even number of steps along each axis is turned. -/
theorem the_lattice_g (S : Set (ℤ × ℤ)) (hK : K S) (a b : ℤ) (δ : ℕ) (hδ : δ ≤ 1) (h0 : (a, b) ∈ S)
    (hρ : ∀ u v : ℤ, (a + u, b + v) ∈ S → (a - 2 * (δ : ℤ) - v, b + u) ∈ S) :
    ∀ i j : ℤ, (a + 2 * i, b + 2 * j) ∈ S := by
  have ray : ∀ k : ℕ, (a + 2 * (k : ℤ), b) ∈ S := fun k => the_ray_g S hK a b δ hδ h0 hρ k k le_rfl
  have yray : ∀ k : ℕ, (a, b + 2 * (k : ℤ)) ∈ S := fun k =>
    yray_of_ray S hK a b δ hδ h0 hρ k (fun k' _ => ray k') k le_rfl
  have quad : ∀ j k : ℕ, (a + 2 * (k : ℤ), b + 2 * (j : ℤ)) ∈ S := fun j k =>
    block_of_rays S hK a b (max j k) (fun k' _ => ray k') (fun k' _ => yray k') j (le_max_left _ _) k
      (le_max_right _ _)
  intro i j
  rcases (show 0 ≤ i ∨ i < 0 by omega) with hi | hi <;> rcases (show 0 ≤ j ∨ j < 0 by omega) with hj | hj
  · exact mem_of_eq (quad j.toNat i.toNat) (by omega) (by omega)
  · have h1 : (a + 2 * (-(δ : ℤ) - j), b + 2 * i) ∈ S :=
      mem_of_eq (quad i.toNat (-(δ : ℤ) - j).toNat) (by omega) (by omega)
    exact mem_of_eq (rotg hρ (rotg hρ (rotg hρ h1))) (by ring) (by ring)
  · have h1 : (a + 2 * j, b + 2 * (-(δ : ℤ) - i)) ∈ S :=
      mem_of_eq (quad (-(δ : ℤ) - i).toNat j.toNat) (by omega) (by omega)
    exact mem_of_eq (rotg hρ h1) (by ring) (by ring)
  · have h1 : (a + 2 * (-(δ : ℤ) - i), b + 2 * (-(δ : ℤ) - j)) ∈ S :=
      mem_of_eq (quad (-(δ : ℤ) - j).toNat (-(δ : ℤ) - i).toNat) (by omega) (by omega)
    exact mem_of_eq (rotg hρ (rotg hρ h1)) (by ring) (by ring)

/-- Under K, every array square turned makes the world the tube array. -/
theorem tube_of_lattice (S : Set (ℤ × ℤ)) (hK : K S) (a b : ℤ) (L : ∀ i j : ℤ, (a + 2 * i, b + 2 * j) ∈ S) :
    S = tubeArray (a, b) := by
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

/-- 3. Under K, if the round about an unturned square keeps the world, the square diagonally above it is turned. -/
theorem the_square_diagonally_above_is_turned (S : Set (ℤ × ℤ)) (hK : K S) (a b : ℤ) (hn : (a, b) ∉ S)
    (hR : KeptByTheRound S (a, b)) : (a + 1, b + 1) ∈ S := by
  obtain ⟨⟨x, y⟩, ⟨h1, c1⟩, -⟩ := hK (a + 1, b + 1)
  simp only [corner] at c1
  rcases (show x = a ∨ x = a + 1 by omega) with hx | hx <;>
    rcases (show y = b ∨ y = b + 1 by omega) with hy | hy <;> subst x <;> subst y
  · exact absurd h1 hn
  · have h2 := hR _ h1
    simp only [rotSq] at h2
    have e := one_square S hK (v := (a, b + 1)) h1 h2 (by simp only [corner]; omega)
      (by simp only [corner]; omega)
    simp only [Prod.mk.injEq] at e; omega
  · have h2 := hR _ h1
    simp only [rotSq] at h2
    have e := one_square S hK (v := (a + 1, b + 1)) h1 h2 (by simp only [corner]; omega)
      (by simp only [corner]; omega)
    simp only [Prod.mk.injEq] at e; omega
  · exact h1

/-- 4. **Under K, the round about any square of the grid that keeps the world makes it a tube array.** -/
theorem the_round_about_any_square_keeping_a_world_with_one_at_every_place_makes_it_a_tube_array
    (S : Set (ℤ × ℤ)) (hK : K S) (s0 : ℤ × ℤ) (hR : KeptByTheRound S s0) : ∃ c, S = tubeArray c := by
  obtain ⟨a, b⟩ := s0
  by_cases h0 : (a, b) ∈ S
  · exact ⟨(a, b), the_round_about_one_turned_square_with_one_at_every_place_gives_the_tube_array S hK (a, b)
      h0 hR⟩
  · have hc := the_square_diagonally_above_is_turned S hK a b h0 hR
    have hρ : ∀ u v : ℤ, (a + 1 + u, b + 1 + v) ∈ S → (a + 1 - 2 * ((1 : ℕ) : ℤ) - v, b + 1 + u) ∈ S := by
      intro u v h
      have h2 := hR _ h
      simp only [rotSq] at h2
      exact mem_of_eq h2 (by push_cast; ring) (by ring)
    exact ⟨(a + 1, b + 1), tube_of_lattice S hK (a + 1) (b + 1)
      (the_lattice_g S hK (a + 1) (b + 1) 1 le_rfl hc hρ)⟩

/-- 5. A quarter turn of the grid whose move's parts add to an odd number is the round about a square. -/
theorem the_quarter_turn_with_an_odd_move_is_a_round (t s : ℤ × ℤ) (ht : (t.1 + t.2) % 2 = 1) :
    onSquare 1 t s = rotSq ((t.1 - 1 - t.2) / 2, (t.1 - 1 + t.2) / 2) s := by
  obtain ⟨t1, t2⟩ := t
  obtain ⟨x, y⟩ := s
  simp only [onSquare, rotBy, offs, rotSq, Prod.mk.injEq] at ht ⊢
  constructor <;> omega

/-- 6. **No quarter turn about a place keeps a world with one turned square at every place.** -/
theorem no_quarter_turn_about_a_place_keeps_a_world_with_one_at_every_place (S : Set (ℤ × ℤ)) (hK : K S)
    (t : ℤ × ℤ) (ht : (t.1 + t.2) % 2 = 0) (hkeep : keeps S 1 t) : False := by
  obtain ⟨t1, t2⟩ := t
  obtain ⟨s, ⟨hs, hc⟩, -⟩ := hK ((t1 - t2) / 2, (t1 + t2) / 2)
  have h2 := (hkeep s).1 hs
  have hc2 := corner_on 1 (t1, t2) _ _ hc
  have hv : onPlace 1 (t1, t2) ((t1 - t2) / 2, (t1 + t2) / 2) = ((t1 - t2) / 2, (t1 + t2) / 2) := by
    simp only [onPlace, rotBy, Prod.mk.injEq] at ht ⊢
    constructor <;> omega
  rw [hv] at hc2
  have e := one_square S hK hs h2 hc hc2
  obtain ⟨x, y⟩ := s
  simp only [onSquare, rotBy, offs, Prod.mk.injEq] at e ht
  omega

/-- 7. The reverse quarter turn, with a move, is the quarter turn with another move. -/
theorem the_reverse_quarter_turn_is_a_quarter_turn (S : Set (ℤ × ℤ)) (t : ℤ × ℤ) (h : keeps S 3 t) :
    keeps S 1 (t.2, -t.1) := by
  intro s
  have e : onSquare 3 t (onSquare 1 (t.2, -t.1) s) = s := by
    obtain ⟨t1, t2⟩ := t
    obtain ⟨x, y⟩ := s
    simp only [onSquare, rotBy, offs, Prod.mk.injEq]
    constructor <;> omega
  have h' := h (onSquare 1 (t.2, -t.1) s)
  rw [e] at h'
  exact h'.symm

/-- 8. **Under K, any quarter turn of the grid, with any move, that keeps the world makes it a tube array.** -/
theorem any_quarter_turn_of_the_grid_keeping_a_world_with_one_at_every_place_makes_it_a_tube_array
    (S : Set (ℤ × ℤ)) (hK : K S) (k : Fin 4) (hk : k = 1 ∨ k = 3) (t : ℤ × ℤ) (hkeep : keeps S k t) :
    ∃ c, S = tubeArray c := by
  have h1 : ∃ t', keeps S 1 t' := by
    rcases hk with rfl | rfl
    · exact ⟨t, hkeep⟩
    · exact ⟨_, the_reverse_quarter_turn_is_a_quarter_turn S t hkeep⟩
  obtain ⟨t', h⟩ := h1
  rcases (show (t'.1 + t'.2) % 2 = 0 ∨ (t'.1 + t'.2) % 2 = 1 by omega) with he | ho
  · exact (no_quarter_turn_about_a_place_keeps_a_world_with_one_at_every_place S hK t' he h).elim
  · refine the_round_about_any_square_keeping_a_world_with_one_at_every_place_makes_it_a_tube_array S hK
      ((t'.1 - 1 - t'.2) / 2, (t'.1 - 1 + t'.2) / 2) ?_
    intro s hs
    rw [← the_quarter_turn_with_an_odd_move_is_a_round t' s ho]
    exact (h s).1 hs

/-- 9. The tube array is kept by a quarter turn of the grid with a move. -/
theorem the_tube_array_is_kept_by_a_quarter_turn_of_the_grid (s0 : ℤ × ℤ) :
    keeps (tubeArray s0) 1 (s0.1 + s0.2 + 1, s0.2 - s0.1) := by
  intro s
  obtain ⟨a, b⟩ := s0
  obtain ⟨x, y⟩ := s
  simp only [tubeArray, Set.mem_ofPred_eq, onSquare, rotBy, offs]
  constructor <;> intro h <;> omega

open APFOne.TubesInSpace in
/-- 10. **In space, under K and closure, a quarter turn about any line along the third axis through a square's
centre, turned or not, gives every tube along the third axis and every section one tube array.** -/
theorem in_space_K_closure_and_a_quarter_turn_about_any_line_along_the_third_axis_give_the_tube_array
    (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) (hK : K3 f) (hC : closure f) (a b : ℤ) (hT : turnKeeps a b f) :
    (∀ d, f 0 d = 0 ∧ f 1 d = 0) ∧ ∃ c, ∀ z, section3 f z = tubeArray c := by
  have hx := no_tube_across f hK hC a b hT
  obtain ⟨c, hc⟩ := the_round_about_any_square_keeping_a_world_with_one_at_every_place_makes_it_a_tube_array
    (section3 f 0) (the_section_meets_K f hK hx 0) (a, b) (by
      rintro ⟨s1, s2⟩ hs
      exact hT 2 (s1, s2, 0) hs)
  exact ⟨hx, c, fun z => by rw [the_section_is_the_same_at_every_height f hK hC z, hc]⟩

end APFOccupant.OneRound

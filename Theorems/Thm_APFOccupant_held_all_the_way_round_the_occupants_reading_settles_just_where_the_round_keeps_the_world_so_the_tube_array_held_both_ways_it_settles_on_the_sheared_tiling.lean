/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_held_all_the_way_round_the_occupants_reading_settles_just_where_the_round_keeps_the_world_so_the_tube_array_held_both_ways_it_settles_on_the_sheared_tiling
title: Held all the way round, the occupant's reading settles just where the round keeps the world, so the tube
 array; held both ways, it settles on the sheared tiling
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 09:52 Pacific: "yes, thats better", to the proposal
 of 09:50: change S3 to "held all the way round at once" and test it, with the sheared tiling as the control.
 Passes 605, 607, 609 and 610.
status: SUPPLIED hypotheses, named in each statement: K, and that the occupant's held reading of every square is
 settled to all or none (R 179 read with the world as a party, with AT49; not ruled). S3 as changed is a test,
 said of the occupant's whole held form, not ruled into the form.
statement:
 1. Held all the way round, the occupant alone is nothing: its four rounds add to nought.
 2. Held both ways round is two of the four: the round and the round three times.
 3. The round about a square is the strip's round on the offset from it.
 4. Four rounds about a square bring every square home.
 5. **Held all round about a square, every reading settles just where the round about that square keeps the
    world.**
 6. **Held both ways about a square, every reading settles just where twice round keeps the world.**
 7. **Under K, held all round about any square with every reading settled, the world is a tube array.**
 8. The tube array settles held all round about any of its squares.
 9. **The control:** the sheared tiling meets K and is no tube array. Held both ways about one of its squares,
    every reading settles; held all round about any of its squares, some reading does not.
note: So S3 as it stood (both ways) lets the sheared tiling through, and S3 as changed (all round) does not.
 Statement 5 is an iff: the premise that every held reading settles is the world's symmetry under the round,
 re-grounded in the occupant's form and R 179, not weakened.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheOccupantHeldAllTheWayRoundItsFourRoundsTogetherHeldBothWaysTwoOfThemAndAReadingSettledToAllOrNone
import Theorems.Thm_APFOccupant_any_quarter_turn_of_the_grid_keeping_a_world_with_one_turned_square_at_every_place_makes_it_the_tube_array_and_no_quarter_turn_about_a_place_keeps_one
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFOccupant.AllRound

open APFOccupant.StripForm APFOne.TilingUnderH APFOccupant.OneRound

/-- 1. Held all the way round, the occupant alone is nothing. -/
theorem held_all_round_the_occupant_alone_is_nothing {R : Type*} [AddCommGroup R] (x : R × R) :
    allRound x = 0 := by
  obtain ⟨a, b⟩ := x
  simp only [allRound, round, crossOne, reenter, Prod.mk_add_mk, Prod.mk_eq_zero]
  constructor <;> abel

/-- 2. Held both ways round is two of the four rounds: the round and the round three times. -/
theorem held_both_ways_is_two_of_the_four {R : Type*} [AddCommGroup R] (x : R × R) :
    bothWays x = round x + round (round (round x)) := by
  obtain ⟨a, b⟩ := x
  simp only [bothWays, roundBack, round, crossOne, reenter, neg_neg]

/-- 3. The round about a square is the strip's round on the offset from it. -/
theorem the_round_about_a_square_is_the_strips_round_on_the_offset (s0 s : ℤ × ℤ) :
    rotSq s0 s = (s0.1 + (round (s.1 - s0.1, s.2 - s0.2)).1, s0.2 + (round (s.1 - s0.1, s.2 - s0.2)).2) := by
  simp only [rotSq, round, crossOne, reenter, Prod.mk.injEq]
  constructor <;> ring

/-- 4. Four rounds about a square bring every square home. -/
theorem four_rounds_about_a_square (s0 s : ℤ × ℤ) : rotSq s0 (rotSq s0 (rotSq s0 (rotSq s0 s))) = s := by
  obtain ⟨a, b⟩ := s0
  obtain ⟨x, y⟩ := s
  simp only [rotSq, Prod.mk.injEq]
  constructor <;> ring

theorem mark_le (S : Set (ℤ × ℤ)) (s : ℤ × ℤ) : mark S s ≤ 1 := by
  unfold mark; split <;> omega

theorem mark_of_mem {S : Set (ℤ × ℤ)} {s : ℤ × ℤ} (h : s ∈ S) : mark S s = 1 := by
  unfold mark; rw [if_pos h]

theorem mark_of_not_mem {S : Set (ℤ × ℤ)} {s : ℤ × ℤ} (h : s ∉ S) : mark S s = 0 := by
  unfold mark; rw [if_neg h]

/-- 5. **Held all round about a square, every reading settles just where the round about that square keeps the
world.** -/
theorem held_all_round_every_reading_settles_just_where_the_round_keeps_the_world (S : Set (ℤ × ℤ))
    (s0 : ℤ × ℤ) : SettledAllRound S s0 ↔ KeptByTheRound S s0 := by
  constructor
  · intro h s hs
    by_contra hn
    have h1 := mark_of_mem hs
    have h2 := mark_of_not_mem hn
    have b3 := mark_le S (rotSq s0 (rotSq s0 s))
    have b4 := mark_le S (rotSq s0 (rotSq s0 (rotSq s0 s)))
    rcases h s with h' | h' <;> (unfold heldAllRound at h'; omega)
  · intro hR s
    by_cases hs : s ∈ S
    · right
      have e1 := hR _ hs
      have e2 := hR _ e1
      have e3 := hR _ e2
      unfold heldAllRound
      simp only [mark_of_mem hs, mark_of_mem e1, mark_of_mem e2, mark_of_mem e3]
    · left
      have n1 : rotSq s0 s ∉ S := fun h => hs (by
        have h4 := hR _ (hR _ (hR _ h)); rwa [four_rounds_about_a_square] at h4)
      have n2 : rotSq s0 (rotSq s0 s) ∉ S := fun h => hs (by
        have h4 := hR _ (hR _ h); rwa [four_rounds_about_a_square] at h4)
      have n3 : rotSq s0 (rotSq s0 (rotSq s0 s)) ∉ S := fun h => hs (by
        have h4 := hR _ h; rwa [four_rounds_about_a_square] at h4)
      unfold heldAllRound
      simp only [mark_of_not_mem hs, mark_of_not_mem n1, mark_of_not_mem n2, mark_of_not_mem n3]

/-- 6. **Held both ways about a square, every reading settles just where twice round keeps the world.** -/
theorem held_both_ways_every_reading_settles_just_where_twice_round_keeps_the_world (S : Set (ℤ × ℤ))
    (s0 : ℤ × ℤ) : SettledBothWays S s0 ↔ KeptByTwiceRound S s0 := by
  constructor
  · intro h t ht
    have hs := h (rotSq s0 (rotSq s0 (rotSq s0 t)))
    unfold heldBothWays at hs
    rw [four_rounds_about_a_square s0 t] at hs
    by_contra hn
    have h1 := mark_of_mem ht
    have h2 := mark_of_not_mem hn
    omega
  · intro h2 s
    by_cases hs : rotSq s0 s ∈ S
    · right
      have h3 := h2 _ hs
      unfold heldBothWays
      simp only [mark_of_mem hs, mark_of_mem h3]
    · left
      have hn : rotSq s0 (rotSq s0 (rotSq s0 s)) ∉ S := fun h => hs (by
        have h5 := h2 _ h; rwa [four_rounds_about_a_square s0 (rotSq s0 s)] at h5)
      unfold heldBothWays
      simp only [mark_of_not_mem hs, mark_of_not_mem hn]

/-- 7. **Under K, held all round about any square with every reading settled, the world is a tube array.** -/
theorem held_all_round_with_every_reading_settled_and_one_at_every_place_the_world_is_a_tube_array
    (S : Set (ℤ × ℤ)) (hK : K S) (s0 : ℤ × ℤ) (h : SettledAllRound S s0) : ∃ c, S = tubeArray c :=
  the_round_about_any_square_keeping_a_world_with_one_at_every_place_makes_it_a_tube_array S hK s0
    ((held_all_round_every_reading_settles_just_where_the_round_keeps_the_world S s0).1 h)

/-- 8. The tube array settles held all round about any of its squares. -/
theorem the_tube_array_settles_held_all_round_about_any_of_its_squares (s0 s : ℤ × ℤ)
    (hs : s ∈ tubeArray s0) : SettledAllRound (tubeArray s0) s :=
  (held_all_round_every_reading_settles_just_where_the_round_keeps_the_world _ s).2
    (the_tube_array_is_kept_by_the_round_about_any_of_its_squares s0 s hs)

/-- 9. **The control.** The sheared tiling meets K and is no tube array. Held both ways about one of its squares
every reading settles; held all round about any of its squares some reading does not. -/
theorem the_sheared_tiling_settles_held_both_ways_but_not_held_all_round :
    K shearedTiling ∧ (∀ c, shearedTiling ≠ tubeArray c) ∧ ((0 : ℤ), (0 : ℤ)) ∈ shearedTiling ∧
      SettledBothWays shearedTiling (0, 0) ∧
      ∀ s ∈ shearedTiling, ¬ SettledAllRound shearedTiling s := by
  obtain ⟨h0, h2⟩ := twice_round_about_one_of_its_squares_keeps_the_sheared_tiling
  refine ⟨the_sheared_tiling_meets_K, the_sheared_tiling_is_no_tube_array, h0,
    (held_both_ways_every_reading_settles_just_where_twice_round_keeps_the_world _ _).2 h2, ?_⟩
  intro s hs h
  exact the_round_about_any_of_its_squares_does_not_keep_the_sheared_tiling s hs
    ((held_all_round_every_reading_settles_just_where_the_round_keeps_the_world _ s).1 h)

end APFOccupant.AllRound

/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_the_knocks_word_at_any_place_reads_the_turn_of_its_square_so_a_move_keeping_every_count_carries_turned_squares_only_to_ones_turned_alike_and_no_tick_carries_the_proper_twin
title: Through any links, the word with the occupant's knock, set at any place, counts against the axis by the
 turns of the square there and the square behind it: four for a quarter turn, nought for its reverse, two
 otherwise. So a move that keeps every count carries a square turned once, with the square behind it flat, only
 to a square turned alike; places so carried all turn alike; and under the checkerboard no move one cell along
 either axis keeps every count. The mirror's proper twin, with any one map on numbers that keeps nought and
 tells numbers apart, carries no tick along the third axis together with a tick in the plane
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 07:59 Pacific: "yes", to this seat's question of 07:53:
 should it type (a) that in the free world, moves keeping every count carry turned squares only to squares
 turned alike, so the tube form, and (b) that the checkerboard's proper twin needs a tick along the third axis
 reversed, which no tick carries. And, 07:59: "also consider a folded mobius strip". Also drawn on: pass 600
 (the general run shift; the word with the knock), pass 601 (the run's own maps; the proper twin, (x, y, z) to
 (y, x + 2, -z)), pass 603 (the knock and a link read as Gaussian numbers), Sib's side-exchange file, record
 135 (b) (no mirror flip), record 180 (the same knock at every place).
status: PROVED as stated, about SUPPLIED data: the world of record's run (row 492), any links, the two link
 patterns. Nothing is derived from the inputs.
statement: in words.
 1. The two parts read as Gaussian numbers: the knock multiplies each by i, a link of n by i to the n, and the
    relay sends (w, a) to (w + i a, w - i a).
 2. At the origin, through any links L, the word with the knock reads against the axis
    i * E P * (1 - i * E m), where m is the turn of the square at the origin plus the turn of the square behind
    it along the first axis. Its count is the norm of 1 - i * i^m: four when m is one, nought when m is three,
    two otherwise.
 3. The same at any place c, by pass 600's shift: the count is that of 1 - i * i^m with m the turns of the
    squares at c and behind c.
 4. If a move by a keeps every count against the axis, the square behind c and the square behind c + a are
    flat, and the squares at c and c + a each turn by one or three, then they turn alike.
 5. So, of any set of places with the square behind each flat and the square at each turned by one or three,
    if every two are carried onto each other by a move that keeps every count, all turn alike.
 6. Under the checkerboard, no move one cell along the second axis, and none one cell along the first, keeps
    every count against the axis.
 7. The proper twin, (x, y, z) to (y, x + 2, -z), with one map f on numbers at every place that keeps nought
    and sends different numbers to different numbers, does not carry both the tick along the first axis to the
    tick along the second and the tick along the third axis to itself, whatever the links, when the links of
    the first and third axes agree at the origin (both are nought in every tube array).
note: The reading. Statement 5 is the one-hand theorem of pass 601, said for moves: under the free world, H read
 on the run as moves that keep every count leaves every turned square turning alike. With the tube form's
 squares (pass 603) it is the tube form, up to naming; the checkerboard fails it (statement 6). Its hypotheses
 are on file or typed: record 180 (the same knock at every place, which the word uses); record 135 (b), no
 mirror flip; and moves, which keep every axis's arrow. Statement 7 closes the proper map that the checkerboard
 would need instead of a mirror: it would have to exchange the parts before a tick along the third axis and
 keep them before a tick in the plane, and one map cannot do both. The world of record's run takes any word, so
 this is the free world. In turn (pass 290's clock) the map may depend on the next tick, and the half turn
 survives (NOTE pass 604).
 What this is not.
 - It does not show that H must be read on the run. That is pass 601's call 2.
 - It does not exclude the in-turn world. That is Sib 269's call: free or in turn.
 - It does not show that every map of the free run that keeps the knock is a move or a relabeling; pass 601
   found that by script.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheTwoPartsAsGaussianNumbersTheTurnOfASquareTheWordWithTheKnockEveryCountAgainstTheAxisAlikeUnderAMoveAndTheMirrorsProperTwin
import Theorems.Thm_APFOne_with_the_occupants_knock_the_same_quarter_turn_everywhere_a_word_with_it_counts_four_at_the_checkerboards_origin_and_nought_one_cell_over_and_the_tube_form_reads_every_word_alike
import Theorems.Thm_APFOccupant_the_worlds_knock_on_each_part_is_the_twist_with_the_first_output_crossed_a_link_is_it_done_n_times_the_tube_forms_turned_squares_take_it_once_the_checkerboards_half_reversed
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFOccupant.OneHand

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links APFOne.AWaysCarrying
open APFOne.TheHandOfAPlace APFOne.TheKnockTellsTheCell APFOccupant.StripCircuit


theorem gw_mk (a b c d : ℤ) : gw ⟨a, b, c, d⟩ = toG (a, b) := rfl
theorem ga_mk (a b c d : ℤ) : ga ⟨a, b, c, d⟩ = toG (c, d) := rfl
theorem toG_gw (v : Num4) : toG (v.r, v.x) = gw v := rfl
theorem toG_ga (v : Num4) : toG (v.y, v.z) = ga v := rfl
theorem toG_one : toG (1, 0) = 1 := by ext <;> simp [toG]
theorem toG_zero : toG (0, 0) = 0 := by ext <;> simp [toG]

theorem gw_iPow (n : ZMod 4) (v : Num4) : gw (iPow n v) = E n * gw v :=
  (Grid.a_link_of_n_read_as_one_gaussian_number_is_i_to_the_n n v).1
theorem ga_iPow (n : ZMod 4) (v : Num4) : ga (iPow n v) = E n * ga v :=
  (Grid.a_link_of_n_read_as_one_gaussian_number_is_i_to_the_n n v).2
theorem gw_iTurn (v : Num4) : gw (iTurn v) = iU * gw v := by
  rw [gw, Grid.the_worlds_knock_on_the_part_with_the_axis_is_the_twist, Grid.the_twist_read_as_one_gaussian_number]
  rfl
theorem ga_iTurn (v : Num4) : ga (iTurn v) = iU * ga v := by
  rw [ga, Grid.the_worlds_knock_on_the_part_against_the_axis_is_the_twist, Grid.the_twist_read_as_one_gaussian_number]
  rfl
theorem gw_relay (v : Num4) : gw (relay v) = gw v + iU * ga v := by
  ext <;> simp [gw, ga, toG, relay, iU, Zsqrtd.re_mul, Zsqrtd.im_mul, sub_eq_add_neg]
theorem ga_relay (v : Num4) : ga (relay v) = gw v - iU * ga v := by
  ext <;> simp [gw, ga, toG, relay, iU, Zsqrtd.re_mul, Zsqrtd.im_mul]

theorem iU_pow_four : iU ^ 4 = 1 := by decide
theorem E_add (a b : ZMod 4) : E (a + b) = E a * E b := by
  rw [E, E, E, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ iU_pow_four).symm
theorem E_norm (n : ZMod 4) : (E n).norm = 1 := by
  fin_cases n <;> decide
theorem iU_norm : iU.norm = 1 := by decide

theorem the_word_against_the_axis_at_the_origin (L : Fin 3 → V3 → ZMod 4) :
    ga (runW L knockLoopWord (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩) =
      iU * E (-L 1 ⟨0, 0, 0⟩ + L 0 ⟨-1, 1, 0⟩ + L 1 ⟨-1, 0, 0⟩ - L 0 ⟨-1, 0, 0⟩) *
        (1 - iU * E (squareTurn L ⟨0, 0, 0⟩ + squareTurn L ⟨-1, 0, 0⟩)) := by
  have hP : E (-L 1 ⟨0, 0, 0⟩) * E (L 0 ⟨-1, 1, 0⟩) * E (L 1 ⟨-1, 0, 0⟩) * E (-L 0 ⟨-1, 0, 0⟩) =
      E (-L 1 ⟨0, 0, 0⟩ + L 0 ⟨-1, 1, 0⟩ + L 1 ⟨-1, 0, 0⟩ - L 0 ⟨-1, 0, 0⟩) := by
    rw [sub_eq_add_neg, E_add, E_add, E_add]
  have hQ : E (-L 1 ⟨0, 0, 0⟩) * E (-L 0 ⟨0, 1, 0⟩) * E (L 1 ⟨1, 0, 0⟩) * E (L 0 ⟨0, 0, 0⟩) =
      E (-L 1 ⟨0, 0, 0⟩ + L 0 ⟨-1, 1, 0⟩ + L 1 ⟨-1, 0, 0⟩ - L 0 ⟨-1, 0, 0⟩) *
        E (squareTurn L ⟨0, 0, 0⟩ + squareTurn L ⟨-1, 0, 0⟩) := by
    rw [← E_add, ← E_add, ← E_add, ← E_add]
    congr 1
    norm_num [squareTurn, ahead]
    ring
  simp only [knockLoopWord, runW, tickThrough, knockAtW, trueFrom, onlyAt, ahead, behind]
  simp only [ga_mk, gw_mk, toG_ga, toG_gw, ga_iPow, gw_iPow, ga_relay, gw_relay, gw_iTurn, ga_iTurn,
    apply_ite gw, apply_ite ga, apply_ite relay]
  norm_num
  simp only [gw_mk, ga_mk, toG_one, toG_zero]
  norm_num
  linear_combination iU * hP - iU * iU * hQ

theorem shiftV_ahead (k : Fin 3) (p c : V3) : shiftV (ahead k p) c = ahead k (shiftV p c) := by
  fin_cases k <;> ext <;> simp [shiftV, ahead, add_right_comm]

theorem squareTurn_pullL (L : Fin 3 → V3 → ZMod 4) (c p : V3) :
    squareTurn (pullL c L) p = squareTurn L (shiftV p c) := by
  simp only [squareTurn, pullL, shiftV_ahead]

theorem shiftV_origin (c : V3) : shiftV ⟨0, 0, 0⟩ c = c := by
  ext <;> simp [shiftV]

theorem shiftV_west (c : V3) : shiftV ⟨-1, 0, 0⟩ c = behind 0 c := by
  ext <;> simp [shiftV, behind, sub_eq_add_neg, add_comm]

theorem the_count_of_one_less_i_times_i_to_the_m (m : ZMod 4) :
    (1 - iU * E m).norm = if m = 1 then 4 else if m = 3 then 0 else 2 := by
  fin_cases m <;> decide

theorem the_word_moved_to_any_place_counts_by_the_turns_of_its_square_and_the_square_behind
    (L : Fin 3 → V3 → ZMod 4) (c : V3) :
    againstCount (runW L (moveWord c knockLoopWord) (onlyAt c ⟨1, 0, 0, 0⟩) c) =
      (1 - iU * E (squareTurn L c + squareTurn L (behind 0 c))).norm := by
  have h := a_moved_word_from_a_moved_place_reads_at_a_moved_place_what_it_reads_through_the_links_read_from_moved_places
    L c knockLoopWord ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩
  rw [shiftV_origin] at h
  rw [h, againstCount, the_word_against_the_axis_at_the_origin, Zsqrtd.norm_mul, Zsqrtd.norm_mul, iU_norm,
    E_norm, one_mul, one_mul, squareTurn_pullL, squareTurn_pullL, shiftV_origin, shiftV_west]

theorem moveWord_moveWord (a c : V3) (l : List WorldStep) :
    moveWord a (moveWord c l) = moveWord (shiftV c a) l := by
  unfold moveWord
  rw [List.map_map]
  congr 1
  funext s
  cases s <;> simp only [Function.comp, moveStep] <;> congr 1 <;> ext <;> simp [shiftV] <;> ring

theorem a_move_keeping_every_count_carries_a_square_turned_once_only_to_one_turned_alike
    (L : Fin 3 → V3 → ZMod 4) (a c : V3) (h : CountsAgainstAlikeUnderMove L a)
    (hw : squareTurn L (behind 0 c) = 0) (hw' : squareTurn L (behind 0 (shiftV c a)) = 0)
    (ho : squareTurn L c = 1 ∨ squareTurn L c = 3)
    (ho' : squareTurn L (shiftV c a) = 1 ∨ squareTurn L (shiftV c a) = 3) :
    squareTurn L (shiftV c a) = squareTurn L c := by
  have h1 := h (moveWord c knockLoopWord) c c ⟨1, 0, 0, 0⟩
  rw [moveWord_moveWord, the_word_moved_to_any_place_counts_by_the_turns_of_its_square_and_the_square_behind,
    the_word_moved_to_any_place_counts_by_the_turns_of_its_square_and_the_square_behind, hw, hw', add_zero,
    add_zero, the_count_of_one_less_i_times_i_to_the_m, the_count_of_one_less_i_times_i_to_the_m] at h1
  rcases ho with h2 | h2 <;> rcases ho' with h3 | h3 <;> rw [h2, h3] at h1 ⊢ <;> revert h1 <;> decide

theorem the_checkerboards_squares (L : Fin 3 → V3 → ZMod 4) (hL : L = cbLinks) :
    squareTurn L ⟨0, 0, 0⟩ = 1 ∧ squareTurn L ⟨0, 2, 0⟩ = 3 ∧ squareTurn L ⟨2, 0, 0⟩ = 3 ∧
      squareTurn L ⟨-1, 0, 0⟩ = 0 ∧ squareTurn L ⟨-1, 2, 0⟩ = 0 ∧ squareTurn L ⟨1, 0, 0⟩ = 0 := by
  subst hL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem under_the_checkerboard_no_move_one_cell_along_either_axis_keeps_every_count :
    ¬ CountsAgainstAlikeUnderMove cbLinks cellY ∧ ¬ CountsAgainstAlikeUnderMove cbLinks ⟨2, 0, 0⟩ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := the_checkerboards_squares cbLinks rfl
  constructor
  · intro h
    have := a_move_keeping_every_count_carries_a_square_turned_once_only_to_one_turned_alike cbLinks cellY
      ⟨0, 0, 0⟩ h (by simpa [behind] using h3) (by simpa [behind, shiftV, cellY] using h4) (Or.inl h0)
      (Or.inr (by simpa [shiftV, cellY] using h1))
    rw [show shiftV ⟨0, 0, 0⟩ cellY = ⟨0, 2, 0⟩ by decide, h0, h1] at this
    exact absurd this (by decide)
  · intro h
    have := a_move_keeping_every_count_carries_a_square_turned_once_only_to_one_turned_alike cbLinks ⟨2, 0, 0⟩
      ⟨0, 0, 0⟩ h (by simpa [behind] using h3) (by simpa [behind, shiftV] using h5) (Or.inl h0)
      (Or.inr (by simpa [shiftV] using h2))
    rw [show shiftV ⟨0, 0, 0⟩ ⟨2, 0, 0⟩ = ⟨2, 0, 0⟩ by decide, h0, h2] at this
    exact absurd this (by decide)

theorem every_two_corners_carried_by_moves_keeping_every_count_turn_alike (L : Fin 3 → V3 → ZMod 4)
    (C : V3 → Prop) (hflat : ∀ c, C c → squareTurn L (behind 0 c) = 0)
    (hodd : ∀ c, C c → squareTurn L c = 1 ∨ squareTurn L c = 3)
    (hcarry : ∀ c c', C c → C c' → ∃ a, shiftV c a = c' ∧ CountsAgainstAlikeUnderMove L a) :
    ∀ c c', C c → C c' → squareTurn L c' = squareTurn L c := by
  intro c c' hc hc'
  obtain ⟨a, ha, h⟩ := hcarry c c' hc hc'
  subst ha
  exact a_move_keeping_every_count_carries_a_square_turned_once_only_to_one_turned_alike L a c h
    (hflat c hc) (hflat _ hc') (hodd c hc) (hodd _ hc')

theorem twinInv_twinPt (p : V3) : twinInv (twinPt p) = p := by
  ext <;> simp [twinInv, twinPt]

theorem the_mirrors_proper_twin_carries_no_tick_along_the_third_axis (f : Num4 → Num4)
    (hf0 : f ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩) (hfi : Function.Injective f) (L L' : Fin 3 → V3 → ZMod 4)
    (h02 : L 0 ⟨0, 0, 0⟩ = L 2 ⟨0, 0, 0⟩) :
    ¬ (twinField f (tickThrough 0 (L 0) (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩)) =
          tickThrough 1 (L' 1) (twinField f (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩)) ∧
        twinField f (tickThrough 2 (L 2) (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩)) =
          tickThrough 2 (L' 2) (twinField f (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩))) := by
  rintro ⟨h1, h2⟩
  have e1 := congrFun h1 ⟨0, 3, 0⟩
  have e2 := congrFun h2 ⟨0, 2, -1⟩
  have hr0 : relay ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by decide
  simp only [twinField, twinInv, tickThrough, trueFrom, onlyAt, ahead, behind] at e1 e2
  norm_num [hf0, hr0, iPow_zero_num] at e1 e2
  rw [← h02] at e2
  have hX : f ⟨(iPow (L 0 ⟨0, 0, 0⟩) (relay ⟨1, 0, 0, 0⟩)).r, (iPow (L 0 ⟨0, 0, 0⟩) (relay ⟨1, 0, 0, 0⟩)).x, 0, 0⟩ =
      f ⟨0, 0, 0, 0⟩ := by
    rw [hf0]
    ext
    · rw [e2]
    · rw [e2]
    · rw [e1]
    · rw [e1]
  have h0 := hfi hX
  have hr := congrArg Num4.r h0
  have hx := congrArg Num4.x h0
  have hk := ((iterate_keeps_nought_with (L 0 ⟨0, 0, 0⟩).val) (relay ⟨1, 0, 0, 0⟩)).1 ⟨hr, hx⟩
  simp [relay] at hk

end APFOccupant.OneHand

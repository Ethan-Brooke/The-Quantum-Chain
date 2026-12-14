/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-13, pass 650; research, record 196)
name: APFOne_under_the_tube_form_the_inversion_through_a_counted_squares_centre_commutes_with_every_word_and_the_knock_so_a_real_map_carrying_the_origins_words_diagonally_across_sends_i_to_i
title: Under the tube form, the inversion through a counted square's centre, with the two parts exchanged and one turn
 a place, commutes with every word of the world's own steps and keeps the knock; so every table a word reads is
 carried to the swap of itself, and every real algebra map carrying the origin's three words to their images
 diagonally across sends i to i
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-13 13:38 Pacific: "650", on the open item "pass 650 (deferred by record
 194)" of MSG builder 378. NOTE pass 649, finding 1 (by script): the inversion carries every word's run from the
 origin to (1, 1, 0), complex-linearly, with the knock kept. Row 499 statement 6 (the same route one cell over), the
 tube form as pass 248 typed it, Sib's tick through links, and row 486's run of the world's own steps.
status: PROVED (standard axioms).
statement: in words. Write L for the tube form's links, g for one turn a place (tubeGauge), and T for the inversion
 on fields (invF).
 1. The inversion is its own inverse, and it takes the place behind along an axis to the place ahead of the image.
 2. The links and the gauge: for every axis k and place p, g p - g (behind k p) = L k (behind k p) + L k (invP p) + 1,
    modulo four. Along the first and third axes both links are nought; along the second, they add to one on an
    even row and to nought on an odd row, whatever the first coordinate.
 3. The relay with the parts exchanged is the relay, exchanged, with the first part turned by i and the second by -i.
 4. T commutes with the tick along every axis through L.
 5. T commutes with the common knock: i goes to i. So T is not the field's mirror, which reverses the knock.
 6. T carries a making at q on side s to a making at invP q on the other side, and the occupant's knock at q to its
    knock at invP q.
 7. So T carries the run of every word to the run of the carried word; a word of ticks and the common knock is
    carried to itself.
 8. A number held alone at p is carried to its parts exchanged, held alone at invP p and turned by g (invP p).
 9. For every word of ticks and the common knock, every two places p and q and every side s, the table the word reads
    at invP q on the other side from invP p is the swap table times the table it reads at q on side s from p,
    times the swap table's adjoint. So the hand of any three such tables is the hand at p.
 10. At the origin: every real algebra map that carries the origin's three words (the side reading, one tick read
    ahead, the four-tick loop read back) to the same words read from (1, 1, 0) at the inverted places, (1, 1, 0),
    (0, 1, 0) and (1, 1, 0), on the other sides, sends i to i; and the swap of the two entries is one such map.
 11. The unit made from those carried words at (1, 1, 0) is minus six times i, the origin's own.
note: This types NOTE pass 649's finding 1. With row 499 statement 6 it carries clause 27's route from the origin's
 class to the diagonal class: the counted square's corner opposite the origin. The words are carried, not kept: a
 tick read ahead along the first axis is carried to one read behind, and every side to the other. Whether that
 counts as the same words at another place, and whether H allows this inversion (record 135 (b): keeps the loop
 counts, with no mirror flip; it is improper as a map of space), is record 194's Q1, held (c); nothing here answers
 it. The adjacent corners are not touched. Research row: not an installed count change (record 196). No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheInversionThroughTheCentreOfATubesCountedSquareTheTwoPartsExchangedOneTurnAPlaceTheFieldAndTheWorldsStepsCarriedAndTheSwapTable
import Theorems.Thm_APFOne_the_word_made_unit_is_three_times_the_hand_times_i_so_a_real_map_carrying_the_words_one_cell_over_sends_i_to_minus_i_under_the_checkerboard_and_to_i_under_the_tube_form
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange
import Mathlib.LinearAlgebra.Matrix.Reindex

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links APFOne.AWaysCarrying
  APFOne.TheHandOfAPlace APFOne.SibsCarryingByComplexMultiples

namespace APFOne.TheTubeInversion

/-! ### 1. The inversion on places -/

theorem invP_invP (p : V3) : invP (invP p) = p := by
  cases p
  simp only [invP, sub_sub_cancel, neg_neg]

theorem invP_eq_iff (p q : V3) : invP p = q ↔ p = invP q :=
  ⟨fun h => by rw [← h, invP_invP], fun h => by rw [h, invP_invP]⟩

theorem invP_behind (k : Fin 3) (p : V3) : invP (behind k p) = ahead k (invP p) := by
  fin_cases k <;> simp only [invP, behind, ahead] <;> ext <;> simp <;> ring

theorem invP_ahead (k : Fin 3) (p : V3) : invP (ahead k p) = behind k (invP p) := by
  have e := invP_behind k (ahead k p)
  rw [behind_ahead] at e
  rw [e, behind_ahead]

/-! ### 2. The links and the gauge -/

theorem tubeLinks_cast (k : Fin 3) (p : V3) :
    tubeLinks k p = ((if k = 1 ∧ p.y % 2 = 0 then (p.x + 1) / 2 else 0 : ℤ) : ZMod 4) := by
  unfold tubeLinks
  split_ifs <;> simp

theorem cast_sub_eq (a b c : ℤ) (h : a - b = c + 1) :
    ((a : ℤ) : ZMod 4) - ((b : ℤ) : ZMod 4) = ((c : ℤ) : ZMod 4) + 1 := by
  rw [show a = b + c + 1 by omega]
  push_cast
  ring

/-- 2. The links and the gauge. -/
theorem the_links_and_the_gauge (k : Fin 3) (p : V3) :
    tubeGauge p - tubeGauge (behind k p) = tubeLinks k (behind k p) + tubeLinks k (invP p) + 1 := by
  rw [tubeLinks_cast, tubeLinks_cast, ← Int.cast_add]
  unfold tubeGauge
  apply cast_sub_eq
  fin_cases k <;> simp only [behind, invP] <;> split_ifs <;> simp_all <;> omega

/-! ### 3. The relay and the exchange -/

theorem swapN_trueFrom (a b : Num4) : swapN (trueFrom a b) = trueFrom (swapN b) (swapN a) := rfl

theorem trueFrom_trueFrom_left (a b c : Num4) : trueFrom (trueFrom a b) c = trueFrom a c := rfl

theorem trueFrom_trueFrom_right (a b c : Num4) : trueFrom a (trueFrom b c) = trueFrom a c := rfl

theorem swapN_iTurn (q : Num4) : swapN (iTurn q) = iTurn (swapN q) := by
  rw [iTurn_apply, iTurn_apply]
  rfl

theorem swapN_iPow (n : ZMod 4) (q : Num4) : swapN (iPow n q) = iPow n (swapN q) := by
  unfold iPow
  exact (Function.Commute.iterate_right (show Function.Commute swapN iTurn from swapN_iTurn) n.val) q

theorem iPow_iTurn_comm (n : ZMod 4) (q : Num4) : iPow n (iTurn q) = iTurn (iPow n q) := by
  unfold iPow
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']

theorem iPow_one_here (q : Num4) : iPow 1 q = iTurn q := rfl

theorem iPow_three_here (q : Num4) : iPow 3 q = iTurn (iTurn (iTurn q)) := rfl

/-- 3. The relay with the parts exchanged. -/
theorem relay_swapN (q : Num4) :
    relay (swapN q) = trueFrom (iPow 1 (swapN (relay q))) (iPow 3 (swapN (relay q))) := by
  rw [iPow_one_here, iPow_three_here]
  simp only [iTurn_apply, relay, swapN, trueFrom]
  ext <;> simp <;> ring

/-! ### 4. A tick carried -/

theorem carry_core (G B I Gb Ga Lb Lp : ZMod 4) (u v : Num4) (h1 : G - I = Lb + Gb + 1)
    (h2 : G + B = -Lp + Ga + 3) :
    iPow G (swapN (trueFrom (iPow B (relay v)) (iPow (-I) (relay u)))) =
      trueFrom (iPow Lb (relay (iPow Gb (swapN u)))) (iPow (-Lp) (relay (iPow Ga (swapN v)))) := by
  rw [swapN_trueFrom, iPow_trueFrom, swapN_iPow, swapN_iPow, ← iPow_add, ← iPow_add, relay_iPow, relay_iPow,
    relay_swapN, relay_swapN, iPow_trueFrom, iPow_trueFrom, iPow_trueFrom, iPow_trueFrom, trueFrom_trueFrom_left,
    trueFrom_trueFrom_right, ← iPow_add, ← iPow_add, ← iPow_add, ← iPow_add]
  rw [show Lb + Gb + 1 = G + -I by linear_combination -h1, show -Lp + Ga + 3 = G + B by linear_combination -h2]

/-- 4. The inversion commutes with the tick along every axis through the tube form. -/
theorem the_inversion_commutes_with_the_tick (k : Fin 3) (ψ : V3 → Num4) :
    invF (tickThrough k (tubeLinks k) ψ) = tickThrough k (tubeLinks k) (invF ψ) := by
  funext p
  simp only [invF, tickThrough, invP_behind, invP_ahead]
  have e1 := the_links_and_the_gauge k p
  have e2 := the_links_and_the_gauge k (ahead k p)
  rw [behind_ahead, invP_ahead] at e2
  have h4 : (4 : ZMod 4) = 0 := rfl
  exact carry_core _ _ _ _ _ _ _ _ _ (by linear_combination e1) (by linear_combination -e2 - h4)

/-! ### 5. The knock -/

/-- 5. The inversion commutes with the common knock: i goes to i. -/
theorem the_inversion_keeps_the_knock (ψ : V3 → Num4) :
    invF (fun p => iTurn (ψ p)) = fun p => iTurn (invF ψ p) := by
  funext p
  simp only [invF]
  rw [swapN_iTurn, iPow_iTurn_comm]

/-! ### 6. Makings and the occupant's knock -/

theorem swapN_partOn (s : Bool) (q : Num4) : swapN (partOn s q) = partOn (!s) (swapN q) := by
  cases s <;> rfl

theorem swapN_zero : swapN ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := rfl

/-- 6. A making carried. -/
theorem the_inversion_carries_a_making (q : V3) (s : Bool) (ψ : V3 → Num4) :
    invF (makeW q s ψ) = makeW (invP q) (!s) (invF ψ) := by
  funext p
  simp only [invF, makeW, onlyAt]
  by_cases h : p = invP q
  · subst h
    rw [if_pos (invP_invP q), if_pos rfl, invP_invP, swapN_partOn, iPow_partOn]
  · have h' : invP p ≠ q := fun e => h ((invP_eq_iff p q).1 e)
    rw [if_neg h', if_neg h, swapN_zero, iPow_zero_num]

/-- 6. The occupant's knock carried. -/
theorem the_inversion_carries_the_occupants_knock (q : V3) (ψ : V3 → Num4) :
    invF (knockAtW q ψ) = knockAtW (invP q) (invF ψ) := by
  funext p
  simp only [invF, knockAtW]
  by_cases h : (invP p).x = q.x ∧ (invP p).y = q.y ∧ (invP p).z = q.z
  · have h' : p.x = (invP q).x ∧ p.y = (invP q).y ∧ p.z = (invP q).z := by
      simp only [invP] at h ⊢
      omega
    rw [if_pos h, if_pos h', swapN_iTurn, iPow_iTurn_comm]
  · have h' : ¬ (p.x = (invP q).x ∧ p.y = (invP q).y ∧ p.z = (invP q).z) := by
      simp only [invP] at h ⊢
      omega
    rw [if_neg h, if_neg h']

/-! ### 7. Every word -/

/-- 7. The inversion carries the run of every word to the run of the carried word. -/
theorem the_inversion_commutes_with_every_word (l : List WorldStep) (ψ : V3 → Num4) :
    invF (runW tubeLinks l ψ) = runW tubeLinks (l.map invStep) (invF ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons st l ih =>
    cases st with
    | tick k =>
      simp only [runW, List.map, invStep]
      rw [ih, the_inversion_commutes_with_the_tick]
    | make q s =>
      simp only [runW, List.map, invStep]
      rw [ih, the_inversion_carries_a_making]
    | knock =>
      simp only [runW, List.map, invStep]
      rw [ih, the_inversion_keeps_the_knock]
    | knockAt q =>
      simp only [runW, List.map, invStep]
      rw [ih, the_inversion_carries_the_occupants_knock]

theorem invStep_moveless (l : List WorldStep) (hl : Moveless l) : l.map invStep = l := by
  induction l with
  | nil => rfl
  | cons st l ih =>
    have ht := ih (moveless_tail st l hl)
    rcases hl st (by simp) with h | ⟨k, h⟩ <;> subst h <;> simp only [List.map, invStep, ht]

/-- 7. A word of ticks and the common knock is carried to itself. -/
theorem the_inversion_commutes_with_every_moveless_word (l : List WorldStep) (hl : Moveless l)
    (ψ : V3 → Num4) : invF (runW tubeLinks l ψ) = runW tubeLinks l (invF ψ) := by
  rw [the_inversion_commutes_with_every_word, invStep_moveless l hl]

/-! ### 8. A number held alone -/

/-- 8. A number held alone at `p`, carried. -/
theorem invF_onlyAt (p : V3) (v : Num4) :
    invF (onlyAt p v) = onlyAt (invP p) (iPow (tubeGauge (invP p)) (swapN v)) := by
  funext x
  simp only [invF, onlyAt]
  by_cases h : x = invP p
  · subst h
    rw [if_pos (invP_invP p), if_pos rfl]
  · have h' : invP x ≠ p := fun e => h ((invP_eq_iff x p).1 e)
    rw [if_neg h', if_neg h, swapN_zero, iPow_zero_num]

/-! ### 9. The tables -/

theorem partC_swapN (s : Bool) (q : Num4) : partC (!s) (swapN q) = partC s q := by
  cases s <;> simp [partC, toC, swapN]

theorem reading_carried (l : List WorldStep) (hl : Moveless l) (p q : V3) (s : Bool) (v : Num4) :
    Complex.I ^ (tubeGauge (invP p)).val * partC (!s) (runW tubeLinks l (onlyAt (invP p) (swapN v)) (invP q)) =
      Complex.I ^ (tubeGauge (invP q)).val * partC s (runW tubeLinks l (onlyAt p v) q) := by
  have e := congrFun (the_inversion_commutes_with_every_moveless_word l hl (onlyAt p v)) (invP q)
  rw [invF_onlyAt, iPow_onlyAt, run_iPow] at e
  simp only [invF, invP_invP] at e
  have e2 := congrArg (partC (!s)) e
  rw [partC_iPow, partC_iPow, partC_swapN] at e2
  exact e2.symm

theorem unit_phase (c d : ℕ) :
    star (Complex.I ^ d * star (Complex.I ^ c)) * (Complex.I ^ d * star (Complex.I ^ c)) = 1 := by
  have h1 := star_I_pow_mul d
  have h2 := star_I_pow_mul c
  rw [star_mul', star_star]
  linear_combination (Complex.I ^ c * star (Complex.I ^ c)) * h1 + h2

theorem solve_phase (c d : ℕ) (x y : ℂ) (h : Complex.I ^ c * x = Complex.I ^ d * y) :
    x = (Complex.I ^ d * star (Complex.I ^ c)) * y := by
  have h2 := star_I_pow_mul c
  linear_combination (star (Complex.I ^ c)) * h + (-x) * h2

theorem readRow_carried (l : List WorldStep) (hl : Moveless l) (p q : V3) (s : Bool) (i : Fin 2) :
    readRow tubeLinks l (invP p) (invP q) (!s) i =
      (Complex.I ^ (tubeGauge (invP q)).val * star (Complex.I ^ (tubeGauge (invP p)).val)) *
        readRow tubeLinks l p q s (Equiv.swap 0 1 i) := by
  fin_cases i
  · have e := reading_carried l hl p q s ⟨0, 0, 1, 0⟩
    simp only [readRow]
    exact solve_phase _ _ _ _ (by simpa [swapN] using e)
  · have e := reading_carried l hl p q s ⟨1, 0, 0, 0⟩
    simp only [readRow]
    exact solve_phase _ _ _ _ (by simpa [swapN] using e)

theorem star_swapW : star swapW = swapW := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapW, Matrix.star_apply]

theorem swapW_mul_self : swapW * swapW = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapW, Matrix.mul_apply, Fin.sum_univ_two]

theorem swapW_conj_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (swapW * M * star swapW) i j = M (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) := by
  rw [star_swapW]
  fin_cases i <;> fin_cases j <;> simp [swapW, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- 9. Every table a word of ticks and the common knock reads is carried to the swap of itself. -/
theorem the_table_read_at_the_inverted_places_on_the_other_side_is_the_swap_of_the_table
    (l : List WorldStep) (hl : Moveless l) (p q : V3) (s : Bool) :
    table tubeLinks l (invP p) (invP q) (!s) = swapW * table tubeLinks l p q s * star swapW := by
  ext i j
  rw [swapW_conj_apply]
  simp only [table, readRow_carried l hl p q s, star_mul']
  have u := unit_phase (tubeGauge (invP p)).val (tubeGauge (invP q)).val
  simp only [star_mul'] at u
  linear_combination (star (readRow tubeLinks l p q s (Equiv.swap 0 1 i)) *
    readRow tubeLinks l p q s (Equiv.swap 0 1 j)) * u

/-- 9. So the hand of any three such tables is the hand at `p`. -/
theorem the_hand_at_the_inverted_place_is_the_hand_here (l₁ l₂ l₃ : List WorldStep) (h₁ : Moveless l₁)
    (h₂ : Moveless l₂) (h₃ : Moveless l₃) (p q₁ q₂ q₃ : V3) (s₁ s₂ s₃ : Bool) :
    hand (table tubeLinks l₁ (invP p) (invP q₁) (!s₁)) (table tubeLinks l₂ (invP p) (invP q₂) (!s₂))
        (table tubeLinks l₃ (invP p) (invP q₃) (!s₃)) =
      hand (table tubeLinks l₁ p q₁ s₁) (table tubeLinks l₂ p q₂ s₂) (table tubeLinks l₃ p q₃ s₃) := by
  rw [the_table_read_at_the_inverted_places_on_the_other_side_is_the_swap_of_the_table l₁ h₁,
    the_table_read_at_the_inverted_places_on_the_other_side_is_the_swap_of_the_table l₂ h₂,
    the_table_read_at_the_inverted_places_on_the_other_side_is_the_swap_of_the_table l₃ h₃]
  exact a_unitary_table_on_both_sides_leaves_the_hand swapW _ _ _ (by rw [star_swapW, swapW_mul_self])

/-! ### 10. At the origin -/

theorem invP_origin : invP ⟨0, 0, 0⟩ = ⟨1, 1, 0⟩ := by
  simp [invP]

theorem invP_ahead_origin : invP (ahead 0 ⟨0, 0, 0⟩) = ⟨0, 1, 0⟩ := by
  simp [invP, ahead]

theorem carried_table_at_the_origin (l : List WorldStep) (hl : Moveless l) (q q' : V3) (hq : invP q = q')
    (s : Bool) : table tubeLinks l ⟨1, 1, 0⟩ q' (!s) = swapW * table tubeLinks l ⟨0, 0, 0⟩ q s * star swapW := by
  rw [← invP_origin, ← hq]
  exact the_table_read_at_the_inverted_places_on_the_other_side_is_the_swap_of_the_table l hl _ _ s

theorem trace_part_swap (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (M 0 0 + M 1 1).re = ((swapW * M * star swapW) 0 0 + (swapW * M * star swapW) 1 1).re := by
  rw [swapW_conj_apply, swapW_conj_apply]
  simp [add_comm]

/-- 10. Every real algebra map carrying the origin's three words to their images diagonally across sends i to i. -/
theorem under_the_tube_form_every_real_map_carrying_the_origins_words_to_their_images_diagonally_across_sends_i_to_i
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hZ : φ (table tubeLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) = table tubeLinks [] ⟨1, 1, 0⟩ ⟨1, 1, 0⟩ false)
    (hY : φ (table tubeLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true) =
      table tubeLinks [.tick 0] ⟨1, 1, 0⟩ ⟨0, 1, 0⟩ false)
    (hE : φ (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false) =
      table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨1, 1, 0⟩ ⟨1, 1, 0⟩ true) :
    φ iOne = iOne := by
  have cZ := carried_table_at_the_origin [] moveless_nil ⟨0, 0, 0⟩ ⟨1, 1, 0⟩ invP_origin true
  have cY := carried_table_at_the_origin [.tick 0] moveless_one_tick (ahead 0 ⟨0, 0, 0⟩) ⟨0, 1, 0⟩
    invP_ahead_origin true
  have cE := carried_table_at_the_origin _ moveless_four_ticks ⟨0, 0, 0⟩ ⟨1, 1, 0⟩ invP_origin false
  simp only [Bool.not_true, Bool.not_false] at cZ cY cE
  have T := fun (l : List WorldStep) (q : V3) (s : Bool) => every_table_is_its_own_adjoint tubeLinks l ⟨0, 0, 0⟩ q s
  have T' := fun (l : List WorldStep) (q : V3) (s : Bool) => every_table_is_its_own_adjoint tubeLinks l ⟨1, 1, 0⟩ q s
  have R := fun (l : List WorldStep) (q : V3) (s : Bool) =>
    every_table_is_real_in_its_second_corner tubeLinks l ⟨0, 0, 0⟩ q s
  have R' := fun (l : List WorldStep) (q : V3) (s : Bool) =>
    every_table_is_real_in_its_second_corner tubeLinks l ⟨1, 1, 0⟩ q s
  have e := a_real_map_carrying_three_tables_to_three_sends_i_by_the_ratio_of_their_hands φ _ _ _ _ _ _
    (T [] _ _).1 (T [] _ _).2 (R [] _ _) (T [.tick 0] _ _).1 (T [.tick 0] _ _).2 (R [.tick 0] _ _)
    (T [.tick 1, .tick 0, .tick 1, .tick 0] _ _).1 (T [.tick 1, .tick 0, .tick 1, .tick 0] _ _).2
    (R [.tick 1, .tick 0, .tick 1, .tick 0] _ _)
    (T' [] _ _).1 (T' [] _ _).2 (R' [] _ _) (T' [.tick 0] _ _).1 (T' [.tick 0] _ _).2 (R' [.tick 0] _ _)
    (T' [.tick 1, .tick 0, .tick 1, .tick 0] _ _).1 (T' [.tick 1, .tick 0, .tick 1, .tick 0] _ _).2
    (R' [.tick 1, .tick 0, .tick 1, .tick 0] _ _)
    hZ hY hE (by rw [cZ]; exact trace_part_swap _) (by rw [cY]; exact trace_part_swap _)
    (by rw [cE]; exact trace_part_swap _)
  have hh := the_hand_at_the_inverted_place_is_the_hand_here [] [.tick 0] [.tick 1, .tick 0, .tick 1, .tick 0]
    moveless_nil moveless_one_tick moveless_four_ticks ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩
    true true false
  rw [invP_origin, invP_ahead_origin] at hh
  simp only [Bool.not_true, Bool.not_false] at hh
  obtain ⟨h0, _⟩ := under_the_tube_form_the_three_have_hand_minus_two_at_the_origin_and_one_cell_over
  rw [hh, h0] at e
  have e2 := congrArg (fun M => (-1 / 6 : ℝ) • M) e
  simp only [smul_smul] at e2
  norm_num at e2
  exact e2

theorem reindex_swap_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.reindexAlgEquiv ℝ ℂ (Equiv.swap (0 : Fin 2) 1) M = swapW * M * star swapW := by
  ext i j
  rw [swapW_conj_apply, Matrix.coe_reindexAlgEquiv]
  simp [Matrix.reindex_apply, Equiv.symm_swap]

theorem reindex_swap_toAlgHom (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.reindexAlgEquiv ℝ ℂ (Equiv.swap (0 : Fin 2) 1)).toAlgHom M = swapW * M * star swapW :=
  reindex_swap_eq M

/-- 10. The swap of the two entries is one such map. -/
theorem under_the_tube_form_the_swap_carries_the_origins_words_to_their_images_diagonally_across_and_keeps_i :
    (Matrix.reindexAlgEquiv ℝ ℂ (Equiv.swap (0 : Fin 2) 1)).toAlgHom (table tubeLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) =
        table tubeLinks [] ⟨1, 1, 0⟩ ⟨1, 1, 0⟩ false ∧
      (Matrix.reindexAlgEquiv ℝ ℂ (Equiv.swap (0 : Fin 2) 1)).toAlgHom
          (table tubeLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true) =
        table tubeLinks [.tick 0] ⟨1, 1, 0⟩ ⟨0, 1, 0⟩ false ∧
      (Matrix.reindexAlgEquiv ℝ ℂ (Equiv.swap (0 : Fin 2) 1)).toAlgHom
          (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false) =
        table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨1, 1, 0⟩ ⟨1, 1, 0⟩ true ∧
      (Matrix.reindexAlgEquiv ℝ ℂ (Equiv.swap (0 : Fin 2) 1)).toAlgHom iOne = iOne := by
  have cZ := carried_table_at_the_origin [] moveless_nil ⟨0, 0, 0⟩ ⟨1, 1, 0⟩ invP_origin true
  have cY := carried_table_at_the_origin [.tick 0] moveless_one_tick (ahead 0 ⟨0, 0, 0⟩) ⟨0, 1, 0⟩
    invP_ahead_origin true
  have cE := carried_table_at_the_origin _ moveless_four_ticks ⟨0, 0, 0⟩ ⟨1, 1, 0⟩ invP_origin false
  simp only [Bool.not_true, Bool.not_false] at cZ cY cE
  simp only [reindex_swap_toAlgHom]
  refine ⟨cZ.symm, cY.symm, cE.symm, ?_⟩
  ext i j
  rw [swapW_conj_apply]
  fin_cases i <;> fin_cases j <;> simp [iOne]

/-! ### 11. The unit made from the carried words -/

/-- 11. The unit made from the carried words at (1, 1, 0) is minus six times i, the origin's own. -/
theorem under_the_tube_form_the_unit_made_from_the_carried_words_at_one_one_nought_is_minus_six_i :
    alt3 (tlR (table tubeLinks [] ⟨1, 1, 0⟩ ⟨1, 1, 0⟩ false))
        (tlR (table tubeLinks [.tick 0] ⟨1, 1, 0⟩ ⟨0, 1, 0⟩ false))
        (tlR (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨1, 1, 0⟩ ⟨1, 1, 0⟩ true)) =
      ((-6 : ℝ) : ℂ) • iOne := by
  have T' := fun (l : List WorldStep) (q : V3) (s : Bool) => every_table_is_its_own_adjoint tubeLinks l ⟨1, 1, 0⟩ q s
  have R' := fun (l : List WorldStep) (q : V3) (s : Bool) =>
    every_table_is_real_in_its_second_corner tubeLinks l ⟨1, 1, 0⟩ q s
  rw [alt3_of_self_adjoint_tables _ _ _ (T' [] _ _).1 (T' [] _ _).2 (R' [] _ _) (T' [.tick 0] _ _).1
    (T' [.tick 0] _ _).2 (R' [.tick 0] _ _) (T' [.tick 1, .tick 0, .tick 1, .tick 0] _ _).1
    (T' [.tick 1, .tick 0, .tick 1, .tick 0] _ _).2 (R' [.tick 1, .tick 0, .tick 1, .tick 0] _ _)]
  have hh := the_hand_at_the_inverted_place_is_the_hand_here [] [.tick 0] [.tick 1, .tick 0, .tick 1, .tick 0]
    moveless_nil moveless_one_tick moveless_four_ticks ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩
    true true false
  rw [invP_origin, invP_ahead_origin] at hh
  simp only [Bool.not_true, Bool.not_false] at hh
  obtain ⟨h0, _⟩ := under_the_tube_form_the_three_have_hand_minus_two_at_the_origin_and_one_cell_over
  rw [hh, h0]
  norm_num

end APFOne.TheTubeInversion

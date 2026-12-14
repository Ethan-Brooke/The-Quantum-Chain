/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 718; research, record 196)
name: APFOne_the_grids_own_words_ending_in_their_context_generate_every_move_at_a_pair_of_places_a_round_of_six_hops_returns_a_way_and_four_rounds_give_its_turn_there
title: The grid's own words that end in their context generate every move at a pair of places: a round of six
 hops returns a way to its place, and four rounds give the way's turn there
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the open step of B30 (rows 1567 and 1568). The author to the builder, 2026-12-14 09:02 Pacific: "proceed".
 Built on the definitions of this pass, on row 1568, and on the grid of Def_APFPaper6_TwoWaysOnTheGrid. Call 35
 (2026-11-27: a word's action at a place is the word followed by a making there) is the reading the rounds fit.
status: PROVED (standard axioms), of the SUPPLIED joint and the SUPPLIED grid world, on the field alone.
statement: in words.
 1. A tick of the first way, at a pair of places, adds to the first heading what was behind, turned, and to the
    second what was ahead, turned: one, i, one, minus i.
 2. Steps along an axis: behind after ahead is where one began, and so on.
 3. A making by the first way at a place leaves a field held there alone, on the side made.
 4. A hop: a tick, then a making one step along the axis on the side that went there, takes a field held at a
    place on one heading to one held at the next place on the side made, times one, i, one or minus i.
 5. A round, six hops along the three axes in turn and back, comes back to its place; what it leaves is held at
    that place alone, times a product of six such numbers.
 6. A making and a round are the first way's words, ending in the context they began in.
 7. The first way's turn at a place is a sum of a making, two rounds, and the reverse of a round after a round.
 8. A move at one place keeps composites, sums and reverses, and doing nothing there is the sum of the two
    makings there. So every move the first way's turn and makings generate is, at a place, in the ring the
    first way's words generate; in particular every move of the first way, and its quarter turn.
 9. The second way's ticks, makings and words are the first way's with the two ways exchanged; so every move of
    the second way at a place is in the ring the second way's words generate.
 10. At a pair of places a move of the first way after a move of the second is the move at the first place after
     the move at the second, and the two commute.
 11. So every move of the joint that goes with sums and with the common quarter turn, done at a pair of places
     alone, is in the ring the two ways' words generate: clause 28 at a pair of places, on the grid's own words.
note: The ring adds sums and reverses of words; no single word is a sum. Words are read on the field: the records
 and the condition that a making runs only where its side is open are set aside. This sharpens the call 35 result
 of 2026-11-27 (the one world's actions at a place generate every complex map of the joint over the reals): here
 the coefficients are whole numbers and the quarter turn is generated, not put in, and every word used ends in the
 context it began in. Research row: not an installed count change (record 196). No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheGridsOwnWordsAtAPairOfPlacesRunsOfAWayThatEndInTheContextTheyBeganTheRingTheyGenerateAndMovesAtAPair
import Theorems.Thm_APFOne_the_k4_target_at_a_pair_of_places_the_models_two_ways_meet_it_each_ways_turn_and_makings_generate_every_move_turns_alone_or_makings_alone_do_not
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFPaper6.MarkGrid APFOne.TheK4Target

namespace APFOne.GridK4

/-! ### 1 to 5. Ticks, hops and rounds of the first way -/

theorem tick_first_at (k : Fin 3) (Ψ : JField) (p q : V3) :
    tickFirst k Ψ p q = (nadd (Ψ (behind k p) q).1 (quarter (Ψ (behind k p) q).2),
      nadd (Ψ (ahead k p) q).1 (nscale (-1) (quarter (Ψ (ahead k p) q).2))) := by
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [tickFirst, swapJ, tickField, APFPaper6.MarkWorld.relay, nadd, quarter, nscale] <;> ring

theorem behind_ahead (k : Fin 3) (p : V3) : behind k (ahead k p) = p := by
  fin_cases k <;> simp [behind, ahead]

theorem ahead_behind (k : Fin 3) (p : V3) : ahead k (behind k p) = p := by
  fin_cases k <;> simp [behind, ahead]

theorem ahead_ahead_ne (k : Fin 3) (p : V3) : ahead k (ahead k p) ≠ p := by
  fin_cases k <;> simp [ahead, V3.ext_iff] <;> omega

theorem behind_behind_ne (k : Fin 3) (p : V3) : behind k (behind k p) ≠ p := by
  fin_cases k <;> simp [behind, V3.ext_iff] <;> omega

theorem made_first_is_single (p : V3) (s : Bool) (Ψ : JField) :
    madeFirstF p s Ψ = single p s (fun q => part s (Ψ p q)) := by
  funext p' q
  by_cases hp : p' = p
  · subst hp
    cases s <;> simp [madeFirstF, single, gainFirst, part, zero4]
  · simp [madeFirstF, single, hp]

theorem hop (k : Fin 3) (t h : Bool) (p0 : V3) (v : V3 → Num4) :
    madeFirstF (move k t p0) t (tickFirst k (single p0 h v)) =
      single (move k t p0) t (fun q => coef t h (v q)) := by
  funext p q
  by_cases hp : p = move k t p0
  · subst hp
    simp only [madeFirstF, single, if_true]
    rw [tick_first_at]
    cases t <;> cases h <;> refine Prod.ext ?_ ?_ <;> ext <;>
      simp [move, single, gainFirst, coef, nadd, quarter, nscale, zero4, behind_ahead, ahead_behind]
  · simp [madeFirstF, single, hp]

theorem the_round_comes_back (a : Fin 3) (p0 : V3) (s1 s2 s3 : Bool) :
    move (a + 1 + 1 + 1 + 1 + 1) (!s3) (move (a + 1 + 1 + 1 + 1) (!s2) (move (a + 1 + 1 + 1) (!s1)
      (move (a + 1 + 1) s3 (move (a + 1) s2 (move a s1 p0))))) = p0 := by
  fin_cases a <;> cases s1 <;> cases s2 <;> cases s3 <;> simp [move, ahead, behind]

theorem a_round_is_held_at_its_place (a : Fin 3) (p0 : V3) (s0 s1 s2 s3 : Bool) (Ψ : JField) :
    round1 a p0 s0 s1 s2 s3 Ψ = single p0 (!s3) (fun q => coef (!s3) (!s2) (coef (!s2) (!s1)
      (coef (!s1) s3 (coef s3 s2 (coef s2 s1 (coef s1 s0 (part s0 (Ψ p0 q)))))))) := by
  rw [round1, roundList, made_first_is_single]
  simp only [walk1, hop]
  rw [the_round_comes_back]

/-! ### 6 and 7. Words, and the first way's turn at a place -/

theorem a_field_map_stays_in_the_ring_written_another_way {S : (JField → JField) → Prop}
    {F G : JField → JField} (hF : GenF S F) (e : ∀ Ψ, F Ψ = G Ψ) : GenF S G := by
  have hFG : F = G := funext e
  exact hFG ▸ hF

theorem a_ring_of_fewer_maps_is_held_by_the_ring_of_more {S T : (JField → JField) → Prop}
    (hST : ∀ F, S F → T F) {G : JField → JField} (hG : GenF S G) : GenF T G := by
  induction hG with
  | mem hF => exact GenF.mem (hST _ hF)
  | one => exact GenF.one
  | comp _ _ ihF ihG => exact GenF.comp ihF ihG
  | add _ _ ihF ihG => exact GenF.add ihF ihG
  | neg _ ih => exact GenF.neg ih

/-- 6. A making is a word of the first way. -/
theorem a_making_is_a_word_of_the_first_way (p : V3) (s : Bool) : Words1 (madeFirstF p s) :=
  ⟨p, s, 0, [], rfl, rfl⟩

/-- 6. A round is a word of the first way, ending in its context. -/
theorem a_round_is_a_word_of_the_first_way (a : Fin 3) (p0 : V3) (s0 s1 s2 s3 : Bool) :
    Words1 (round1 a p0 s0 s1 s2 s3) :=
  ⟨p0, s0, a, roundList a p0 s1 s2 s3, by simp [roundList], rfl⟩

/-- 7. The first way's turn at a place: a making, two rounds, and the reverse of a round after a round. -/
theorem the_first_ways_turn_at_a_place_from_rounds (a : Fin 3) (p0 : V3) (Ψ : JField) :
    at1 p0 wayTurn1 Ψ =
      fadd (fadd (madeFirstF p0 true Ψ) (round1 a p0 true false true true Ψ))
        (fadd (fneg (round1 a p0 true true true false (round1 a p0 false true true false Ψ)))
          (round1 a p0 false true true true Ψ)) := by
  simp only [a_round_is_held_at_its_place, made_first_is_single]
  funext p q
  by_cases hp : p = p0
  · subst hp
    refine Prod.ext ?_ ?_ <;> ext <;>
      simp [at1, single, fadd, fneg, jadd, jneg, jcmul, cmul, nadd, coef, part, quarter, nscale, zero4,
        wayTurn1, actFirst, APFPaper6.MarkWorld.relay, unitTop, unitBottom]
  · refine Prod.ext ?_ ?_ <;> ext <;>
      simp [at1, single, fadd, fneg, jadd, jneg, jcmul, cmul, nadd, zeroJ, hp]

theorem the_first_ways_turn_at_a_place_is_in_the_ring_of_its_words (p0 : V3) :
    GenF Words1 (at1 p0 wayTurn1) :=
  a_field_map_stays_in_the_ring_written_another_way
    (GenF.add
      (GenF.add (GenF.mem (a_making_is_a_word_of_the_first_way p0 true))
        (GenF.mem (a_round_is_a_word_of_the_first_way 0 p0 true false true true)))
      (GenF.add
        (GenF.neg (GenF.comp (GenF.mem (a_round_is_a_word_of_the_first_way 0 p0 true true true false))
          (GenF.mem (a_round_is_a_word_of_the_first_way 0 p0 false true true false))))
        (GenF.mem (a_round_is_a_word_of_the_first_way 0 p0 false true true true))))
    (fun Ψ => (the_first_ways_turn_at_a_place_from_rounds 0 p0 Ψ).symm)

/-! ### 8. Moves at a place -/

theorem nought_plus_nought (J : Joint2) (h : J = zeroJ) : jadd J J = zeroJ := by
  subst h
  refine Prod.ext ?_ ?_ <;> ext <;> simp [jadd, nadd, zeroJ]

theorem at1_comp (p0 : V3) (f g : Joint2 → Joint2) : at1 p0 (f ∘ g) = at1 p0 f ∘ at1 p0 g := by
  funext Ψ p q
  by_cases hp : p = p0 <;> simp [at1, hp]

theorem at1_one (p0 : V3) (Ψ : JField) :
    at1 p0 id Ψ = fadd (madeFirstF p0 true Ψ) (madeFirstF p0 false Ψ) := by
  funext p q
  by_cases hp : p = p0
  · subst hp
    refine Prod.ext ?_ ?_ <;> ext <;> simp [at1, madeFirstF, gainFirst, fadd, jadd, nadd]
  · refine Prod.ext ?_ ?_ <;> ext <;> simp [at1, madeFirstF, fadd, jadd, nadd, zeroJ, hp]

/-- 8. A move at one place keeps the ring: what the moves of a set generate is, at a place, in the ring of
what the moves of the set give there. -/
theorem a_move_at_a_place_of_a_generated_move {S : (Joint2 → Joint2) → Prop} {N : (JField → JField) → Prop}
    (p0 : V3) (hS : ∀ f, S f → GenF N (at1 p0 f)) (h1 : GenF N (at1 p0 id)) {f : Joint2 → Joint2}
    (hf : Generated S f) : GenF N (at1 p0 f) := by
  induction hf with
  | mem hg => exact hS _ hg
  | one => exact h1
  | comp _ _ ihf ihg => rw [at1_comp]; exact GenF.comp ihf ihg
  | @add f g _ _ ihf ihg =>
    refine a_field_map_stays_in_the_ring_written_another_way (GenF.add ihf ihg) (fun Ψ => ?_)
    funext p q
    by_cases hp : p = p0
    · simp [at1, fadd, hp]
    · simp only [at1, fadd, if_neg hp]
      exact nought_plus_nought zeroJ rfl
  | @neg f _ ih =>
    refine a_field_map_stays_in_the_ring_written_another_way (GenF.neg ih) (fun Ψ => ?_)
    funext p q
    by_cases hp : p = p0
    · simp [at1, fneg, hp]
    · simp only [at1, fneg, if_neg hp]
      refine Prod.ext ?_ ?_ <;> ext <;> simp [jneg, jcmul, cmul, zeroJ]

theorem the_first_ways_making_at_a_place_is_a_word (p0 : V3) (s : Bool) :
    at1 p0 (wayMake1 s) = madeFirstF p0 s := by
  funext Ψ p q
  by_cases hp : p = p0
  · subst hp
    cases s <;> refine Prod.ext ?_ ?_ <;> ext <;>
      simp [at1, madeFirstF, wayMake1, gainFirst, actFirst, APFPaper6.MarkWorld.partOn, cmul, nadd, unitTop,
        unitBottom]
  · simp [at1, madeFirstF, hp]

/-- 8. Every move of the first way, done at a place, is in the ring the first way's words generate. -/
theorem every_move_of_the_first_way_at_a_place_is_in_the_ring_of_its_words (p0 : V3) (A B : Num4) :
    GenF Words1 (at1 p0 (actFirst A B)) := by
  have hR : Generated (fun f => f = wayTurn1 ∨ ∃ s : Bool, f = wayMake1 s) wayTurn1 :=
    Generated.mem (Or.inl rfl)
  have hT : Generated (fun f => f = wayTurn1 ∨ ∃ s : Bool, f = wayMake1 s) (wayMake1 true) :=
    Generated.mem (Or.inr ⟨true, rfl⟩)
  have hF : Generated (fun f => f = wayTurn1 ∨ ∃ s : Bool, f = wayMake1 s) (wayMake1 false) :=
    Generated.mem (Or.inr ⟨false, rfl⟩)
  have hgen : Generated (fun f => f = wayTurn1 ∨ ∃ s : Bool, f = wayMake1 s) (actFirst A B) := by
    refine a_move_of_the_first_way_is_generated_by_its_four_unit_moves
      the_first_ways_turn_and_makings_generate_the_common_quarter_turn ?_ ?_ ?_ ?_ A B
    · exact generated_of_eq hT (fun J => by
        refine Prod.ext ?_ ?_ <;> ext <;>
          simp only [actFirst, wayMake1, APFPaper6.MarkWorld.partOn, cmul, nadd, unitTop, unitBottom, zero4])
    · exact generated_of_eq (Generated.comp (Generated.comp hF hR) hT) (fun J => by
        refine Prod.ext ?_ ?_ <;> ext <;>
          simp only [actFirst, wayMake1, wayTurn1, APFPaper6.MarkWorld.partOn, APFPaper6.MarkWorld.relay,
            cmul, nadd, unitTop, unitBottom, zero4, Function.comp] <;> ring)
    · exact generated_of_eq
        (Generated.neg (Generated.comp the_first_ways_turn_and_makings_generate_the_common_quarter_turn
          (Generated.comp (Generated.comp hT hR) hF))) (fun J => by
        refine Prod.ext ?_ ?_ <;> ext <;>
          simp only [actFirst, wayMake1, wayTurn1, APFPaper6.MarkWorld.partOn, APFPaper6.MarkWorld.relay,
            jneg, jcmul, jquarter, quarter, cmul, nadd, unitTop, unitBottom, zero4, Function.comp] <;> ring)
    · exact generated_of_eq hF (fun J => by
        refine Prod.ext ?_ ?_ <;> ext <;>
          simp only [actFirst, wayMake1, APFPaper6.MarkWorld.partOn, cmul, nadd, unitTop, unitBottom, zero4])
  refine a_move_at_a_place_of_a_generated_move p0 (fun f hf => ?_) ?_ hgen
  · rcases hf with rfl | ⟨s, rfl⟩
    · exact the_first_ways_turn_at_a_place_is_in_the_ring_of_its_words p0
    · rw [the_first_ways_making_at_a_place_is_a_word]
      exact GenF.mem (a_making_is_a_word_of_the_first_way p0 s)
  · exact a_field_map_stays_in_the_ring_written_another_way
      (GenF.add (GenF.mem (a_making_is_a_word_of_the_first_way p0 true))
        (GenF.mem (a_making_is_a_word_of_the_first_way p0 false)))
      (fun Ψ => (at1_one p0 Ψ).symm)

/-! ### 9. The second way: the first with the ways exchanged -/

theorem swap_swap (J : Joint2) : swapJ (swapJ J) = J := by
  refine Prod.ext ?_ ?_ <;> ext <;> rfl

theorem exch_exch (Ψ : JField) : exch (exch Ψ) = Ψ := by
  funext p q
  exact swap_swap _

theorem the_second_ways_tick_is_the_first_ways_with_the_ways_exchanged (k : Fin 3) (Ψ : JField) :
    tickSecond k Ψ = exch (tickFirst k (exch Ψ)) := by
  funext p q
  simp only [exch, tickFirst, tickSecond, swap_swap]

theorem the_second_ways_making_is_the_first_ways_with_the_ways_exchanged (q0 : V3) (s : Bool) (Ψ : JField) :
    madeSecondF q0 s Ψ = exch (madeFirstF q0 s (exch Ψ)) := by
  funext p q
  by_cases hq : q = q0
  · subst hq
    cases s <;> refine Prod.ext ?_ ?_ <;> ext <;>
      simp [exch, madeSecondF, madeFirstF, gainSecond, gainFirst, swapJ, APFPaper6.MarkWorld.partOn]
  · simp [exch, madeSecondF, madeFirstF, hq, swapJ, zeroJ]

theorem the_second_ways_run_is_the_first_ways_with_the_ways_exchanged (L : List (V3 × Bool)) :
    ∀ (a : Fin 3) (Ψ : JField), walk2 a L Ψ = exch (walk1 a L (exch Ψ)) := by
  induction L with
  | nil => intro a Ψ; simp [walk1, walk2, exch_exch]
  | cons x rest ih =>
    intro a Ψ
    obtain ⟨q, s⟩ := x
    simp only [walk1, walk2]
    rw [ih, the_second_ways_making_is_the_first_ways_with_the_ways_exchanged,
      the_second_ways_tick_is_the_first_ways_with_the_ways_exchanged, exch_exch, exch_exch]

theorem swap_add (J K : Joint2) : swapJ (jadd J K) = jadd (swapJ J) (swapJ K) := by
  refine Prod.ext ?_ ?_ <;> ext <;> rfl

theorem swap_neg (J : Joint2) : swapJ (jneg J) = jneg (swapJ J) := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [swapJ, jneg, jcmul, cmul]

/-- 9. What the first way's words generate, with the ways exchanged, the second way's words generate. -/
theorem the_ring_of_the_second_ways_words_is_the_first_ways_exchanged {G : JField → JField}
    (hG : GenF Words1 G) : GenF Words2 (fun Ψ => exch (G (exch Ψ))) := by
  induction hG with
  | @mem G hw =>
    obtain ⟨p, s, a, L, hL, rfl⟩ := hw
    refine GenF.mem ⟨p, s, a, L, hL, ?_⟩
    funext Ψ
    rw [the_second_ways_run_is_the_first_ways_with_the_ways_exchanged,
      the_second_ways_making_is_the_first_ways_with_the_ways_exchanged, exch_exch]
  | one =>
    exact a_field_map_stays_in_the_ring_written_another_way GenF.one (fun Ψ => (exch_exch Ψ).symm)
  | @comp F G _ _ ihF ihG =>
    exact a_field_map_stays_in_the_ring_written_another_way (GenF.comp ihF ihG)
      (fun Ψ => by simp only [Function.comp, exch_exch])
  | @add F G _ _ ihF ihG =>
    exact a_field_map_stays_in_the_ring_written_another_way (GenF.add ihF ihG)
      (fun Ψ => by funext p q; simp only [fadd, exch, swap_add])
  | @neg F _ ih =>
    exact a_field_map_stays_in_the_ring_written_another_way (GenF.neg ih)
      (fun Ψ => by funext p q; simp only [fneg, exch, swap_neg])

theorem the_second_ways_move_is_the_first_ways_with_the_ways_exchanged (C D : Num4) (J : Joint2) :
    swapJ (actFirst C D (swapJ J)) = actSecond C D J := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [swapJ, actFirst, actSecond, opOn, cmul, nadd] <;> ring

/-- 9. Every move of the second way, done at a place, is in the ring the second way's words generate. -/
theorem every_move_of_the_second_way_at_a_place_is_in_the_ring_of_its_words (q0 : V3) (C D : Num4) :
    GenF Words2 (at2 q0 (actSecond C D)) := by
  refine a_field_map_stays_in_the_ring_written_another_way
    (the_ring_of_the_second_ways_words_is_the_first_ways_exchanged
      (every_move_of_the_first_way_at_a_place_is_in_the_ring_of_its_words q0 C D)) (fun Ψ => ?_)
  funext p q
  by_cases hq : q = q0
  · simp [exch, at1, at2, hq, the_second_ways_move_is_the_first_ways_with_the_ways_exchanged]
  · simp [exch, at1, at2, hq, swapJ, zeroJ]

/-! ### 10 and 11. At a pair of places -/

theorem a_move_of_a_way_leaves_nought (A B : Num4) : actFirst A B zeroJ = zeroJ ∧ actSecond A B zeroJ = zeroJ := by
  constructor <;> refine Prod.ext ?_ ?_ <;> ext <;> simp [actFirst, actSecond, opOn, cmul, nadd, zeroJ]

/-- 10. At a pair of places, a move of the first way after one of the second is the move at the first place
after the move at the second. -/
theorem a_product_at_a_pair_is_the_product_of_the_moves_at_each_place (p0 q0 : V3) (A B C D : Num4)
    (Ψ : JField) :
    atPair p0 q0 (fun J => actFirst A B (actSecond C D J)) Ψ = at1 p0 (actFirst A B) (at2 q0 (actSecond C D) Ψ) := by
  funext p q
  by_cases hp : p = p0 <;> by_cases hq : q = q0 <;>
    simp [atPair, at1, at2, hp, hq, (a_move_of_a_way_leaves_nought A B).1]

/-- 10. The moves at the two places commute. -/
theorem the_moves_at_the_two_places_commute (p0 q0 : V3) (A B C D : Num4) (Ψ : JField) :
    at1 p0 (actFirst A B) (at2 q0 (actSecond C D) Ψ) = at2 q0 (actSecond C D) (at1 p0 (actFirst A B) Ψ) := by
  funext p q
  by_cases hp : p = p0 <;> by_cases hq : q = q0 <;>
    simp [at1, at2, hp, hq, (a_move_of_a_way_leaves_nought A B).1, (a_move_of_a_way_leaves_nought C D).2,
      operations_on_the_two_ways_commute]

/-- 11. Every move of the joint that goes with sums and with the common quarter turn, done at a pair of places
alone, is in the ring the two ways' own words generate. -/
theorem the_grids_own_words_generate_every_move_at_a_pair_of_places (p0 q0 : V3) (h : Joint2 → Joint2)
    (hh : GoesWith h) : GenF (fun F => Words1 F ∨ Words2 F) (atPair p0 q0 h) := by
  have prod : ∀ A B C D : Num4,
      GenF (fun F => Words1 F ∨ Words2 F) (atPair p0 q0 (fun J => actFirst A B (actSecond C D J))) :=
    fun A B C D => a_field_map_stays_in_the_ring_written_another_way
      (GenF.comp
        (a_ring_of_fewer_maps_is_held_by_the_ring_of_more (fun F hF => Or.inl hF)
          (every_move_of_the_first_way_at_a_place_is_in_the_ring_of_its_words p0 A B))
        (a_ring_of_fewer_maps_is_held_by_the_ring_of_more (fun F hF => Or.inr hF)
          (every_move_of_the_second_way_at_a_place_is_in_the_ring_of_its_words q0 C D)))
      (fun Ψ => (a_product_at_a_pair_is_the_product_of_the_moves_at_each_place p0 q0 A B C D Ψ).symm)
  refine a_field_map_stays_in_the_ring_written_another_way
    (GenF.add
      (GenF.add (prod (readTop (h unitJoint00)) (readTop (h unitJoint10)) unitTop zero4)
        (prod (readBottom (h unitJoint00)) (readBottom (h unitJoint10)) unitBottom zero4))
      (GenF.add (prod (readTop (h unitJoint01)) (readTop (h unitJoint11)) zero4 unitTop)
        (prod (readBottom (h unitJoint01)) (readBottom (h unitJoint11)) zero4 unitBottom)))
    (fun Ψ => ?_)
  funext p q
  by_cases hpq : p = p0 ∧ q = q0
  · simp only [fadd, atPair, if_pos hpq]
    rw [every_such_move_is_a_sum_of_four_products_of_a_move_of_each_way h hh (Ψ p q)]
    rfl
  · simp only [fadd, atPair, if_neg hpq]
    exact nought_plus_nought _ (nought_plus_nought zeroJ rfl)

end APFOne.GridK4

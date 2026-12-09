/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_complex_unit_from_the_bridges_effects_is_not_a_matter_of_an_odd_loop_count_it_is_lost_where_every_loop_count_is_nought_or_a_half_turn_and_under_a_quarter_turn_in_every_square
title: The condition of 14:19, set beside the links
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: At 14:19 this seat typed: the real algebra the bridge's effects generate is closed under multiplying by
 i exactly where some effect has an off-corner of real part not nought. This file joins that to what is on file
 about the links: the builder's loop counts and turns at each place (27 November), and this seat's patterns no
 word can see (28 November). Every statement is about the SUPPLIED one world, one way, through the links named,
 read by the bridge as the builder filed it. Nothing is derived from the inputs.
status: PROVED as stated, each theorem on the hypotheses it names. Built at this seat with no message. Nothing
 is derived from the inputs.
statement: in words. 1. A turn of the links at each place leaves the off-corner of every effect. So it does not
 change whether the algebra the effects generate is closed under multiplying by i. 2. Through the links turned
 over, the real part of every effect's off-corner is the negative. So the algebra is closed under multiplying by
 i exactly where some effect's off-corner has one real part through the links and another through the links
 turned over. 3. Where every loop count is nought or a half turn, at every place, every effect has an off-corner
 of real part nought, and the effects do not generate i times one. In particular where every loop count is
 nought. 4. Where twice the links are a pattern no word can see, the effects do not generate i times one. 5. A
 control. Under a quarter turn through every square of the plane of the first two axes, every loop count in that
 plane is one, and at every place the effects do not generate i times one. So an odd loop count is not the
 condition. 6. Beside it: under the tube form the loop count at the origin's square is one, and at every place
 the effects generate every two by two complex table. 7. A pattern no word can see, added to any links, leaves
 the algebra the effects generate. So the tube form with a half turn added through every square of that plane
 still generates every table.
note: What this is not. 3 and 4 are one direction only. Whether links whose effects do not generate i times one
 must have twice their links such a pattern, up to a turn at each place, is not typed. Nothing here says a
 weight is a probability. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_bridges_effects_generate_the_complex_unit_exactly_where_some_word_tells_the_both_ones_number_from_its_turned_over_so_under_the_tube_form_at_every_place_and_at_even_links_never
import Theorems.Thm_APFSib_a_word_cannot_see_a_half_turn_through_every_square_or_a_checkerboard_of_opposite_quarter_turns_and_where_twice_the_links_are_such_a_pattern_every_effect_is_real

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFSib.BridgeComplexLinks
open APFBridge APFSib.BridgeComplex

/-- 1. A turn of the links at each place leaves the off-corner of every effect. -/
theorem a_turn_of_the_links_at_each_place_leaves_the_off_corner_of_every_effect
    (g : V3 → ZMod 4) (L : APFOne.Quarter.LinksQ) (p : V3) (x : Eff p) :
    effOf (APFOne.Quarter.turnLinksAll g L) p x 0 1 = effOf L p x 0 1 := by
  simp only [effOf, outer]
  rw [Finset.sum_congr rfl (fun o _ => APFSib.CountEverywhere.overlap_turn g L x.1.1 p o.1.1 o.2)]

/-- 1. So it does not change whether the algebra the effects generate is closed under multiplying by i. -/
theorem a_turn_of_the_links_at_each_place_does_not_change_whether_the_algebra_the_bridges_effects_generate_is_closed_under_i
    (g : V3 → ZMod 4) (L : APFOne.Quarter.LinksQ) (p : V3) :
    (∀ M ∈ Algebra.adjoin ℝ (Set.range (effOf (APFOne.Quarter.turnLinksAll g L) p)), Complex.I • M ∈ Algebra.adjoin ℝ (Set.range (effOf (APFOne.Quarter.turnLinksAll g L) p))) ↔
      (∀ M ∈ Algebra.adjoin ℝ (Set.range (effOf L p)), Complex.I • M ∈ Algebra.adjoin ℝ (Set.range (effOf L p))) := by
  rw [the_algebra_the_bridges_effects_generate_is_closed_under_i_exactly_where_some_effect_has_an_off_corner_of_real_part_not_nought,
    the_algebra_the_bridges_effects_generate_is_closed_under_i_exactly_where_some_effect_has_an_off_corner_of_real_part_not_nought]
  simp only [a_turn_of_the_links_at_each_place_leaves_the_off_corner_of_every_effect]

/-- 2. Through the links turned over, the real part of every effect's off-corner is the negative. -/
theorem through_the_links_turned_over_the_real_part_of_every_effects_off_corner_is_the_negative
    (L : APFOne.Quarter.LinksQ) (p : V3) (x : Eff p) :
    (effOf (APFOne.Mirror.negLinks L) p x 0 1).re = -(effOf L p x 0 1).re := by
  rw [APFSib.Invisible.effOf_off_corner_negLinks L p x]
  simp

/-- 2. So the algebra is closed under multiplying by i exactly where some effect's off-corner has one real part
through the links and another through the links turned over. -/
theorem the_algebra_the_bridges_effects_generate_is_closed_under_i_exactly_where_some_effects_off_corner_tells_the_links_from_the_links_turned_over
    (L : APFOne.Quarter.LinksQ) (p : V3) :
    (∀ M ∈ Algebra.adjoin ℝ (Set.range (effOf L p)), Complex.I • M ∈ Algebra.adjoin ℝ (Set.range (effOf L p))) ↔
      ∃ x : Eff p, (effOf L p x 0 1).re ≠ (effOf (APFOne.Mirror.negLinks L) p x 0 1).re := by
  rw [the_algebra_the_bridges_effects_generate_is_closed_under_i_exactly_where_some_effect_has_an_off_corner_of_real_part_not_nought]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun h => hx ?_⟩
    rw [through_the_links_turned_over_the_real_part_of_every_effects_off_corner_is_the_negative] at h
    linarith
  · rintro ⟨x, hx⟩
    refine ⟨x, fun h0 => hx ?_⟩
    rw [through_the_links_turned_over_the_real_part_of_every_effects_off_corner_is_the_negative, h0, neg_zero]

/-- 3. Where every loop count is nought or a half turn, at every place, every effect has an off-corner of real part
nought. -/
theorem where_every_loop_count_is_nought_or_a_half_turn_every_effect_at_every_place_has_an_off_corner_of_real_part_nought
    (L : APFOne.Quarter.LinksQ)
    (hL : ∀ k k' q, APFOne.Quarter.loopCount L k k' q = 0 ∨ APFOne.Quarter.loopCount L k k' q = 2)
    (p : V3) (x : Eff p) : (effOf L p x 0 1).re = 0 := by
  obtain ⟨g, hg⟩ := (APFOne.Quarter.two_ways_of_linking_are_one_turn_apart_exactly_when_their_loop_counts_agree
    L (APFOne.Mirror.negLinks L)).2 (fun k k' q => by
      rw [APFOne.Mirror.loopCount_negLinks]
      exact ((APFOne.Mirror.nought_or_half _).1 (hL k k' q)).symm)
  have h1 := a_turn_of_the_links_at_each_place_leaves_the_off_corner_of_every_effect g
    (APFOne.Mirror.negLinks L) p x
  rw [hg] at h1
  have h2 := through_the_links_turned_over_the_real_part_of_every_effects_off_corner_is_the_negative L p x
  rw [← h1] at h2
  linarith

/-- 3. So there, at every place, the effects do not generate i times one, and the algebra they generate is not
closed under multiplying by i. -/
theorem where_every_loop_count_is_nought_or_a_half_turn_the_bridges_effects_do_not_generate_the_complex_unit
    (L : APFOne.Quarter.LinksQ)
    (hL : ∀ k k' q, APFOne.Quarter.loopCount L k k' q = 0 ∨ APFOne.Quarter.loopCount L k k' q = 2)
    (p : V3) :
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉ Algebra.adjoin ℝ (Set.range (effOf L p)) ∧
      ¬ (∀ M ∈ Algebra.adjoin ℝ (Set.range (effOf L p)), Complex.I • M ∈ Algebra.adjoin ℝ (Set.range (effOf L p))) := by
  have hI := where_every_effect_has_an_off_corner_of_real_part_nought_the_bridges_effects_do_not_generate_the_complex_unit
    L p (where_every_loop_count_is_nought_or_a_half_turn_every_effect_at_every_place_has_an_off_corner_of_real_part_nought
      L hL p)
  exact ⟨hI, fun hc => hI (hc 1 (Subalgebra.one_mem _))⟩

/-- 3. In particular where every loop count is nought. -/
theorem where_every_loop_count_is_nought_the_bridges_effects_do_not_generate_the_complex_unit
    (L : APFOne.Quarter.LinksQ) (hL : ∀ k k' q, APFOne.Quarter.loopCount L k k' q = 0) (p : V3) :
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉ Algebra.adjoin ℝ (Set.range (effOf L p)) :=
  (where_every_loop_count_is_nought_or_a_half_turn_the_bridges_effects_do_not_generate_the_complex_unit
    L (fun k k' q => Or.inl (hL k k' q)) p).1

/-- 4. Where twice the links are a pattern no word can see, the effects do not generate i times one. -/
theorem where_twice_the_links_are_a_pattern_no_word_can_see_the_bridges_effects_do_not_generate_the_complex_unit
    (L : APFOne.Quarter.LinksQ)
    (h1 : ∀ k j q, 2 * L k (ahead j (ahead j q)) = 2 * L k q) (h2 : ∀ k q, 2 * L k q + 2 * L k (ahead k q) = 0)
    (p : V3) :
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉ Algebra.adjoin ℝ (Set.range (effOf L p)) :=
  where_every_effect_has_an_off_corner_of_real_part_nought_the_bridges_effects_do_not_generate_the_complex_unit
    L p (APFSib.Invisible.where_twice_the_links_are_invisible_every_off_corner_has_real_part_nought L h1 h2 p)

/-- 5. A control. Under a quarter turn through every square of the plane of the first two axes, every loop count
in that plane is one, and at every place the effects do not generate i times one. -/
theorem under_a_quarter_turn_through_every_square_of_one_plane_every_loop_count_there_is_one_and_the_bridges_effects_do_not_generate_the_complex_unit :
    (∀ q : V3, APFOne.Quarter.loopCount (fun k q => if k = 1 then ((q.x : ℤ) : ZMod 4) else 0) 0 1 q = 1) ∧
      ∀ p : V3, Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉
        Algebra.adjoin ℝ (Set.range (effOf (fun k q => if k = 1 then ((q.x : ℤ) : ZMod 4) else 0) p)) :=
  ⟨fun q => (APFSib.Invisible.a_quarter_turn_through_every_square_of_one_plane q).1,
    fun p => where_every_effect_has_an_off_corner_of_real_part_nought_the_bridges_effects_do_not_generate_the_complex_unit
      _ p (APFSib.Invisible.under_a_quarter_turn_through_every_square_of_one_plane_every_off_corner_has_real_part_nought p)⟩

/-- 6. Beside it: under the tube form the loop count at the origin's square is one, and at every place the effects
generate every two by two complex table. -/
theorem under_the_tube_form_the_loop_count_at_the_origins_square_is_one_and_at_every_place_the_bridges_effects_generate_every_table :
    APFOne.Quarter.loopCount APFOne.TubeForm.tubeFormLinks 0 1 ⟨0, 0, 0⟩ = 1 ∧
      ∀ p : V3, Algebra.adjoin ℝ (Set.range (effOf APFOne.TubeForm.tubeFormLinks p)) = ⊤ := by
  refine ⟨?_, under_the_tube_form_at_every_place_the_bridges_effects_generate_every_two_by_two_complex_table⟩
  rw [APFOne.TubeForm.tube_form_loop_count]
  simp

/-- 7. A pattern no word can see, added to any links, leaves the algebra the effects generate. -/
theorem a_pattern_no_word_can_see_added_to_the_links_leaves_the_algebra_the_bridges_effects_generate
    (L D : APFOne.Quarter.LinksQ) (hD1 : ∀ k j q, D k (ahead j (ahead j q)) = D k q)
    (hD2 : ∀ k q, D k q + D k (ahead k q) = 0) (p : V3) :
    Algebra.adjoin ℝ (Set.range (effOf (fun k q => L k q + D k q) p)) =
      Algebra.adjoin ℝ (Set.range (effOf L p)) := by
  have h : effOf (fun k q => L k q + D k q) p = effOf L p :=
    funext (fun x => APFSib.Invisible.effOf_invisible L D hD1 hD2 p x)
  rw [h]

/-- 7. So the tube form with a half turn added through every square of that plane still generates every table. -/
theorem the_tube_form_with_a_half_turn_added_through_every_square_of_one_plane_still_generates_every_table (p : V3) :
    Algebra.adjoin ℝ (Set.range (effOf (fun k q => APFOne.TubeForm.tubeFormLinks k q + (if k = 1 then 2 * ((q.x : ℤ) : ZMod 4) else 0)) p)) = ⊤ := by
  have h : effOf (fun k q => APFOne.TubeForm.tubeFormLinks k q + (if k = 1 then 2 * ((q.x : ℤ) : ZMod 4) else 0)) p = effOf APFOne.TubeForm.tubeFormLinks p :=
    funext (fun x =>
      APFSib.Invisible.the_tube_form_with_a_half_turn_added_through_every_square_of_one_plane_gives_every_effect_alike p x)
  rw [h]
  exact under_the_tube_form_at_every_place_the_bridges_effects_generate_every_two_by_two_complex_table p

end APFSib.BridgeComplexLinks

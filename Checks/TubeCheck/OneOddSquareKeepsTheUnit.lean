import Theorems.Thm_APFSib_the_complex_unit_from_the_bridges_effects_is_not_a_matter_of_an_odd_loop_count_it_is_lost_where_every_loop_count_is_nought_or_a_half_turn_and_under_a_quarter_turn_in_every_square
import Theorems.Thm_APFOne_the_tube_form_has_a_loop_count_of_one_on_every_even_square_every_place_reads_as_one_of_four_classes_and_from_every_place_six_ticks_see_the_mirror

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links
open APFBridge APFSib.BridgeComplex APFSib.BridgeComplexLinks
open APFOne.TubeForm (vadd vsub moveField pullLinks moveWord moveStep)

namespace APFSib.OneOddSquare

/-- The unit at a place: the real algebra the bridge's effects generate is closed under multiplying by i. -/
def Unit (L : APFOne.Quarter.LinksQ) (p : V3) : Prop :=
  ∀ M ∈ Algebra.adjoin ℝ (Set.range (effOf L p)), Complex.I • M ∈ Algebra.adjoin ℝ (Set.range (effOf L p))

theorem moveWord_of_noMake (a : V3) : ∀ l : List APFOne.Mirror.OneStep, NoMake l → moveWord a l = l := by
  intro l hl
  unfold moveWord
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro st hst
  cases st with
  | tick k => rfl
  | make q s => exact absurd rfl (hl _ hst q s)
  | knock => rfl

theorem behind_vadd (k : Fin 3) (p a : V3) : behind k (vadd p a) = vadd (behind k p) a := by
  rcases APFPaper6.MarkGrid.every_axis k with rfl | rfl | rfl <;> ext <;> simp only [behind, vadd] <;> ring

/-- A read of a word with no making, through links read from moved places, is the read through the links at the
moved places. -/
theorem reading_pull (L : APFOne.Quarter.LinksQ) (a : V3) (l : List APFOne.Mirror.OneStep) (hl : NoMake l)
    (p q : V3) (s : Bool) (v : Num4) :
    reading (pullLinks a L) l p q s v = reading L l (vadd p a) (vadd q a) s v := by
  unfold reading
  have h := APFOne.TubeForm.runThrough_move L a l (onlyAt p v)
  rw [moveWord_of_noMake a l hl, ← APFOne.TubeForm.onlyAt_move] at h
  rw [h]
  simp only [moveField, APFOne.TubeForm.vsub_vadd]

/-- The places a word with no making reaches, moved, are the places it reaches from the moved start. -/
theorem reach_image (a : V3) : ∀ (l : List APFOne.Mirror.OneStep) (S : Finset V3), NoMake l →
    reach (S.image (fun q => vadd q a)) l = (reach S l).image (fun q => vadd q a) := by
  intro l
  induction l with
  | nil => intro S _; rfl
  | cons st l ih =>
    intro S hl
    have hl' : NoMake l := fun st' h' => hl st' (List.mem_cons_of_mem _ h')
    cases st with
    | tick k =>
      simp only [reach]
      rw [← ih _ hl']
      congr 1
      rw [Finset.image_union, Finset.image_image, Finset.image_image, Finset.image_image, Finset.image_image]
      congr 1 <;> apply Finset.image_congr <;> intro x _ <;>
        simp only [Function.comp, APFOne.TubeForm.ahead_vadd, behind_vadd]
    | make q s => exact absurd rfl (hl _ List.mem_cons_self q s)
    | knock => simp only [reach]; exact ih S hl'

/-- 1. **A move keeps the unit.** Where links have the unit at the moved place, the links read from moved places
have it at the place. -/
theorem a_move_keeps_the_unit (L : APFOne.Quarter.LinksQ) (a p : V3) (h : Unit L (vadd p a)) :
    Unit (pullLinks a L) p := by
  unfold Unit at h ⊢
  rw [the_algebra_the_bridges_effects_generate_is_closed_under_i_exactly_where_some_word_tells_the_both_ones_number_from_its_turned_over] at h ⊢
  obtain ⟨m, o, hne⟩ := h
  have ho : o.1.1 ∈ (reach {p} m.1).image (fun q => vadd q a) := by
    rw [← reach_image a m.1 {p} m.2, Finset.image_singleton]; exact o.1.2
  obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp ho
  refine ⟨m, ⟨⟨q, hq⟩, o.2⟩, ?_⟩
  rw [reading_pull L a m.1 m.2, reading_pull L a m.1 m.2, hqe]
  exact hne

theorem negLinks_negLinks (L : APFOne.Quarter.LinksQ) : APFOne.Mirror.negLinks (APFOne.Mirror.negLinks L) = L := by
  funext k q; simp [APFOne.Mirror.negLinks]

/-- 2. **The hand keeps the unit.** Links and the links turned over have the unit at the same places. -/
theorem the_hand_keeps_the_unit (L : APFOne.Quarter.LinksQ) (p : V3) (h : Unit L p) :
    Unit (APFOne.Mirror.negLinks L) p := by
  unfold Unit at h ⊢
  rw [the_algebra_the_bridges_effects_generate_is_closed_under_i_exactly_where_some_effects_off_corner_tells_the_links_from_the_links_turned_over] at h ⊢
  obtain ⟨x, hx⟩ := h
  exact ⟨x, by rw [negLinks_negLinks]; exact fun e => hx e.symm⟩

theorem tube_unit (p : V3) : Unit APFOne.TubeForm.tubeFormLinks p := by
  intro M _
  rw [under_the_tube_form_at_every_place_the_bridges_effects_generate_every_two_by_two_complex_table p]
  exact Algebra.mem_top

/-- 3. **Every one-odd-square pattern keeps the unit at every place.** The tube form read from places moved by any
step, in either hand, has the unit at every place. With row 493 these are A2's cheapest patterns on the period-two
family, so the step of Sib's 244 done by hand is typed. -/
theorem every_one_odd_square_pattern_keeps_the_unit_at_every_place (a p : V3) :
    Unit (pullLinks a APFOne.TubeForm.tubeFormLinks) p ∧
      Unit (APFOne.Mirror.negLinks (pullLinks a APFOne.TubeForm.tubeFormLinks)) p := by
  have h := a_move_keeps_the_unit _ a p (tube_unit (vadd p a))
  exact ⟨h, the_hand_keeps_the_unit _ p h⟩

/-- 4. Their loop counts are the tube form's at the moved squares, and its negatives. -/
theorem their_loop_counts (a : V3) (k k' : Fin 3) (q : V3) :
    APFOne.Quarter.loopCount (pullLinks a APFOne.TubeForm.tubeFormLinks) k k' q =
        APFOne.Quarter.loopCount APFOne.TubeForm.tubeFormLinks k k' (vadd q a) ∧
      APFOne.Quarter.loopCount (APFOne.Mirror.negLinks (pullLinks a APFOne.TubeForm.tubeFormLinks)) k k' q =
        -APFOne.Quarter.loopCount APFOne.TubeForm.tubeFormLinks k k' (vadd q a) := by
  refine ⟨APFOne.TubeForm.loopCount_pullLinks _ a k k' q, ?_⟩
  rw [APFOne.Mirror.loopCount_negLinks, APFOne.TubeForm.loopCount_pullLinks]

end APFSib.OneOddSquare

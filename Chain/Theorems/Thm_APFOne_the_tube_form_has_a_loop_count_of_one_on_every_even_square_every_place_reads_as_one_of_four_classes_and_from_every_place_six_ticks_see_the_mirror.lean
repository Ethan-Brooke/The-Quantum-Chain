/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_the_tube_form_has_a_loop_count_of_one_on_every_even_square_every_place_reads_as_one_of_four_classes_and_from_every_place_six_ticks_see_the_mirror
title: The tube form, typed. Its loop count is one on every square of the plane of the first two axes whose corners have both coordinates even, and nought on every other square. A word moved by a place reads at the moved place as the word reads through links read from moved places; the tube form read from places moved by an even step has the tube form's loop counts, so it is one turn of the tube form; so every place reads as its class, one of four. From every place, six ticks and a making leave the number with both parts one and its mirror the weights nought and thirty-two
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 13:31 Pacific: "yes, proceed as advised" (Amendment C to THE ONE PLAN,
 step 2); 14:12: "Sorry - tube form. And it will come in handy later for the kernal. Proceed."; 14:25: "Correct
 this error - it is tube form not tube farm". This file restates the file of pass 248 under the name the author
 gives; no statement or proof is changed. This seat's scripts outside Lean (13:16 to 14:13 Pacific). Pass 240
 (two ways of linking are one turn apart exactly when their loop counts agree); passes 245 and 246; Sib's tick
 through turned links.
status: Every statement is about the SUPPLIED quarter-turn one world, one way, under the tube form. Nothing is
 derived from the inputs. The joint, and K2's clauses at every place, are not typed here.
statement: in words.
 1. The tube form's loop count on the square of the first two axes at q is one when both of q's first two coordinates
    are even, minus one for the same square taken the other way round, and nought otherwise.
 2. A place moved forward and back is the place; ahead and behind commute with moving.
 3. A tick through links, on a moved field, is the moved tick through the links read from moved places; the same
    holds for a making at a moved place, the common quarter turn, and every list of steps with its makings moved.
 4. So a moved word reads at a moved place as the word reads through links read from moved places.
 5. A turn at each place with its links, and the common quarter turn, leave every record weight at any place.
 6. The loop counts of links read from moved places are the loop counts at the moved squares; for the tube form and a
    move whose first two coordinates are even, they are the tube form's own.
 7. So every place reads as its class: a word moved to a place leaves there what the word leaves at the place's
    class, whose first two coordinates are the place's taken modulo two and whose third is nought.
 8. At each of the four classes, six ticks and one of the two makings leave the number with both parts one the
    weight nought and its mirror the weight thirty-two; so from every place six ticks see the mirror.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, or any of its clauses, is discharged. Nothing here is a gauge group or a
 field.
-/
import Definitions.Def_APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace
import Theorems.Thm_APFOne_a_word_through_links_reads_a_numbers_mirror_as_the_word_through_the_links_turned_over_so_where_every_loop_count_is_nought_or_a_half_turn_no_word_sees_the_mirror

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFOne.TubeForm

theorem tube_form_loop_count (k k' : Fin 3) (q : V3) :
    APFOne.Quarter.loopCount tubeFormLinks k k' q =
      if k = 0 ∧ k' = 1 ∧ q.x % 2 = 0 ∧ q.y % 2 = 0 then 1
      else if k = 1 ∧ k' = 0 ∧ q.x % 2 = 0 ∧ q.y % 2 = 0 then -1 else 0 := by
  obtain ⟨x, y, z⟩ := q
  fin_cases k <;> fin_cases k' <;>
    simp [APFOne.Quarter.loopCount, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
      APFOne.AtAPlace.ahead_two_eq]
  all_goals by_cases hy : y % 2 = 0 <;> by_cases hx : x % 2 = 0 <;> simp only [hy, hx, if_true, if_false,
    and_true, and_false, sub_self]
  · rw [show (x + 1 + 1) / 2 = (x + 1) / 2 + 1 by omega]; push_cast; ring
  · rw [show (x + 1 + 1) / 2 = (x + 1) / 2 by omega]; simp
  · rw [show (x + 1 + 1) / 2 = (x + 1) / 2 + 1 by omega]; push_cast; ring
  · rw [show (x + 1 + 1) / 2 = (x + 1) / 2 by omega]; simp


theorem vadd_vsub (p a : V3) : vadd (vsub p a) a = p := by
  simp only [vadd, vsub, sub_add_cancel]

theorem vsub_vadd (p a : V3) : vsub (vadd p a) a = p := by
  simp only [vadd, vsub, add_sub_cancel_right]

theorem behind_vsub (k : Fin 3) (p a : V3) : behind k (vsub p a) = vsub (behind k p) a := by
  rcases APFPaper6.MarkGrid.every_axis k with rfl | rfl | rfl <;> ext <;> simp only [behind, vsub] <;> ring

theorem ahead_vsub (k : Fin 3) (p a : V3) : ahead k (vsub p a) = vsub (ahead k p) a := by
  rcases APFPaper6.MarkGrid.every_axis k with rfl | rfl | rfl <;> ext <;> simp only [ahead, vsub] <;> ring

theorem ahead_vadd (k : Fin 3) (p a : V3) : ahead k (vadd p a) = vadd (ahead k p) a := by
  rcases APFPaper6.MarkGrid.every_axis k with rfl | rfl | rfl <;> ext <;> simp only [ahead, vadd] <;> ring

theorem vadd_vsub_self (p c : V3) : vadd c (vsub p c) = p := by
  ext <;> simp only [vadd, vsub] <;> ring

theorem tickThrough_move (k : Fin 3) (lnk : V3 → ZMod 4) (a : V3) (ψ : V3 → Num4) :
    tickThrough k lnk (moveField a ψ) = moveField a (tickThrough k (fun q => lnk (vadd q a)) ψ) := by
  funext p
  simp only [tickThrough, moveField]
  rw [behind_vsub, ahead_vsub, vadd_vsub, ← behind_vsub, vadd_vsub]

theorem make_move (q : V3) (s : Bool) (a : V3) (ψ : V3 → Num4) :
    APFOne.AtAPlace.makeAt (vadd q a) s (moveField a ψ) = moveField a (APFOne.AtAPlace.makeAt q s ψ) := by
  funext p
  simp only [APFOne.AtAPlace.makeAt, moveField, onlyAt]
  by_cases h : p = vadd q a
  · subst h; simp [vsub_vadd]
  · have h' : vsub p a ≠ q := fun e => h (by rw [← e, vadd_vsub])
    simp [h, h']

theorem runThrough_move (L : APFOne.Quarter.LinksQ) (a : V3) (l : List APFOne.Mirror.OneStep) :
    ∀ ψ : V3 → Num4, APFOne.Mirror.runThrough L (moveWord a l) (moveField a ψ) =
      moveField a (APFOne.Mirror.runThrough (pullLinks a L) l ψ) := by
  induction l with
  | nil => intro ψ; rfl
  | cons st l ih =>
    intro ψ
    cases st with
    | tick k =>
      show APFOne.Mirror.runThrough L (moveWord a l) (tickThrough k (L k) (moveField a ψ)) = _
      rw [tickThrough_move, ih]; rfl
    | make q s =>
      show APFOne.Mirror.runThrough L (moveWord a l) (APFOne.AtAPlace.makeAt (vadd q a) s (moveField a ψ)) = _
      rw [make_move, ih]; rfl
    | knock =>
      show APFOne.Mirror.runThrough L (moveWord a l) (fun p => iTurn (moveField a ψ p)) = _
      exact ih (fun p => iTurn (ψ p))

theorem onlyAt_move (p a : V3) (v : Num4) : onlyAt (vadd p a) v = moveField a (onlyAt p v) := by
  funext q
  simp only [moveField, onlyAt]
  by_cases h : q = vadd p a
  · subst h; simp [vsub_vadd]
  · have h' : vsub q a ≠ p := fun e => h (by rw [← e, vadd_vsub])
    simp [h, h']

theorem a_moved_word_reads_at_a_moved_place_as_the_word_through_links_read_from_moved_places
    (L : APFOne.Quarter.LinksQ) (a : V3) (l : List APFOne.Mirror.OneStep) (s : Bool) (p : V3) (v : Num4) :
    recordWeightAt L (moveWord a l) s (vadd p a) v = recordWeightAt (pullLinks a L) l s p v := by
  unfold recordWeightAt
  rw [onlyAt_move, runThrough_move]
  simp only [moveField, vsub_vadd]

theorem onlyAt_turned (g : V3 → ZMod 4) (p : V3) (v : Num4) :
    onlyAt p (iPow (g p) v) = turnAtEach g (onlyAt p v) := by
  funext q
  by_cases h : q = p
  · subst h; simp [turnAtEach, onlyAt]
  · simp [turnAtEach, onlyAt, h, iPow_zero_num]

theorem a_turn_at_each_place_with_its_links_leaves_every_record_weight_at_any_place
    (g : V3 → ZMod 4) (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (s : Bool) (p : V3) (v : Num4) :
    recordWeightAt (APFOne.Quarter.turnLinksAll g L) l s p (iPow (g p) v) = recordWeightAt L l s p v := by
  unfold recordWeightAt
  rw [onlyAt_turned, APFOne.Mirror.runThrough_turned]
  simp only [turnAtEach]
  rw [← iPow_partOn, APFOne.Quarter.iPow_keeps_the_weight]

theorem the_common_quarter_turn_leaves_every_record_weight_at_any_place (L : APFOne.Quarter.LinksQ)
    (l : List APFOne.Mirror.OneStep) (s : Bool) (p : V3) (c : ZMod 4) (v : Num4) :
    recordWeightAt L l s p (iPow c v) = recordWeightAt L l s p v := by
  have e : APFOne.Quarter.turnLinksAll (fun _ => c) L = L := by
    funext k
    exact turnLinks_const k c (L k)
  have h := a_turn_at_each_place_with_its_links_leaves_every_record_weight_at_any_place (fun _ => c) L l s p v
  rw [e] at h
  exact h

theorem loopCount_pullLinks (L : APFOne.Quarter.LinksQ) (a : V3) (k k' : Fin 3) (q : V3) :
    APFOne.Quarter.loopCount (pullLinks a L) k k' q = APFOne.Quarter.loopCount L k k' (vadd q a) := by
  simp only [APFOne.Quarter.loopCount, pullLinks, ahead_vadd]

theorem the_tube_form_read_from_places_moved_by_an_even_step_has_the_tube_forms_loop_counts (a : V3)
    (hx : a.x % 2 = 0) (hy : a.y % 2 = 0) (k k' : Fin 3) (q : V3) :
    APFOne.Quarter.loopCount (pullLinks a tubeFormLinks) k k' q = APFOne.Quarter.loopCount tubeFormLinks k k' q := by
  rw [loopCount_pullLinks, tube_form_loop_count, tube_form_loop_count]
  have e1 : (vadd q a).x % 2 = q.x % 2 := by simp only [vadd]; omega
  have e2 : (vadd q a).y % 2 = q.y % 2 := by simp only [vadd]; omega
  rw [e1, e2]

theorem every_place_reads_as_its_class_under_the_tube_form (l : List APFOne.Mirror.OneStep) (s : Bool) (p : V3)
    (v : Num4) :
    recordWeightAt tubeFormLinks (moveWord (vsub p (classOf p)) l) s p v = recordWeightAt tubeFormLinks l s (classOf p) v := by
  set a := vsub p (classOf p) with ha
  have hx : a.x % 2 = 0 := by simp only [ha, vsub, classOf]; omega
  have hy : a.y % 2 = 0 := by simp only [ha, vsub, classOf]; omega
  obtain ⟨g, hg⟩ := (APFOne.Quarter.two_ways_of_linking_are_one_turn_apart_exactly_when_their_loop_counts_agree
    (pullLinks a tubeFormLinks) tubeFormLinks).2
    (the_tube_form_read_from_places_moved_by_an_even_step_has_the_tube_forms_loop_counts a hx hy)
  have hp : vadd (classOf p) a = p := by rw [ha, vadd_vsub_self]
  have ht := a_turn_at_each_place_with_its_links_leaves_every_record_weight_at_any_place g tubeFormLinks l s (classOf p)
    (iPow (-g (classOf p)) v)
  rw [← iPow_add, add_neg_cancel, iPow_zero] at ht
  conv_lhs => rw [← hp]
  rw [a_moved_word_reads_at_a_moved_place_as_the_word_through_links_read_from_moved_places, ← hg, ht,
    the_common_quarter_turn_leaves_every_record_weight_at_any_place]

theorem iPow_three (q : Num4) : iPow 3 q = ⟨q.x, -q.r, q.z, -q.y⟩ := by
  show iTurn (iTurn (iTurn q)) = _
  simp only [iTurn_apply, neg_neg]

theorem iPow_neg_one (q : Num4) : iPow (-1) q = ⟨q.x, -q.r, q.z, -q.y⟩ := iPow_three q

theorem iPow_neg_two (q : Num4) : iPow (-2) q = ⟨-q.r, -q.x, -q.y, -q.z⟩ := two_quarter_turns_are_the_sign q

theorem fin_two_ne_one : ((2 : Fin 3) = 1) = False := by decide

theorem from_the_class_nought_nought_six_ticks_and_the_making_against_leave_nought_and_thirty_two :
    recordWeightAt tubeFormLinks APFOne.Mirror.sixTickList false ⟨0, 0, 0⟩ ⟨1, 0, 1, 0⟩ = 0 ∧
      recordWeightAt tubeFormLinks APFOne.Mirror.sixTickList false ⟨0, 0, 0⟩ ⟨1, 0, -1, 0⟩ = 32 := by
  simp only [recordWeightAt, APFOne.Mirror.sixTickList, APFOne.Mirror.runThrough, tickThrough, tubeFormLinks,
    APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt,
    V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom,
    APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn, weight]
  norm_num

theorem from_the_class_one_nought_six_ticks_and_the_making_with_leave_nought_and_thirty_two :
    recordWeightAt tubeFormLinks APFOne.Mirror.sixTickList true ⟨1, 0, 0⟩ ⟨1, 0, 1, 0⟩ = 0 ∧
      recordWeightAt tubeFormLinks APFOne.Mirror.sixTickList true ⟨1, 0, 0⟩ ⟨1, 0, -1, 0⟩ = 32 := by
  simp only [recordWeightAt, APFOne.Mirror.sixTickList, APFOne.Mirror.runThrough, tickThrough, tubeFormLinks,
    APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt,
    V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    two_quarter_turns_are_the_sign, iTurn_apply, trueFrom,
    APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn, weight]
  norm_num

theorem from_the_class_nought_one_six_ticks_and_the_making_against_leave_nought_and_thirty_two :
    recordWeightAt tubeFormLinks APFOne.Mirror.sixTickList false ⟨0, 1, 0⟩ ⟨1, 0, 1, 0⟩ = 0 ∧
      recordWeightAt tubeFormLinks APFOne.Mirror.sixTickList false ⟨0, 1, 0⟩ ⟨1, 0, -1, 0⟩ = 32 := by
  simp only [recordWeightAt, APFOne.Mirror.sixTickList, APFOne.Mirror.runThrough, tickThrough, tubeFormLinks,
    APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt,
    V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom,
    APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn, weight]
  norm_num

theorem from_the_class_one_one_six_ticks_and_the_making_with_leave_nought_and_thirty_two :
    recordWeightAt tubeFormLinks APFOne.Mirror.sixTickList true ⟨1, 1, 0⟩ ⟨1, 0, 1, 0⟩ = 0 ∧
      recordWeightAt tubeFormLinks APFOne.Mirror.sixTickList true ⟨1, 1, 0⟩ ⟨1, 0, -1, 0⟩ = 32 := by
  simp only [recordWeightAt, APFOne.Mirror.sixTickList, APFOne.Mirror.runThrough, tickThrough, tubeFormLinks,
    APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt,
    V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iPow_neg_two, iTurn_apply, trueFrom,
    APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn, weight]
  norm_num

theorem moveWord_sixTickList (a : V3) : moveWord a APFOne.Mirror.sixTickList = APFOne.Mirror.sixTickList := rfl

theorem from_every_place_under_the_tube_form_six_ticks_and_a_making_tell_the_mirror_pair_apart (p : V3) :
    ∃ s : Bool, recordWeightAt tubeFormLinks APFOne.Mirror.sixTickList s p ⟨1, 0, 1, 0⟩ = 0 ∧
      recordWeightAt tubeFormLinks APFOne.Mirror.sixTickList s p ⟨1, 0, -1, 0⟩ = 32 := by
  have e : ∀ (s : Bool) (v : Num4), recordWeightAt tubeFormLinks APFOne.Mirror.sixTickList s p v =
      recordWeightAt tubeFormLinks APFOne.Mirror.sixTickList s (classOf p) v := by
    intro s v
    rw [← every_place_reads_as_its_class_under_the_tube_form, moveWord_sixTickList]
  simp only [e]
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy
  · refine ⟨false, ?_⟩
    rw [show classOf p = ⟨0, 0, 0⟩ by simp [classOf, hx, hy]]
    exact from_the_class_nought_nought_six_ticks_and_the_making_against_leave_nought_and_thirty_two
  · refine ⟨false, ?_⟩
    rw [show classOf p = ⟨0, 1, 0⟩ by simp [classOf, hx, hy]]
    exact from_the_class_nought_one_six_ticks_and_the_making_against_leave_nought_and_thirty_two
  · refine ⟨true, ?_⟩
    rw [show classOf p = ⟨1, 0, 0⟩ by simp [classOf, hx, hy]]
    exact from_the_class_one_nought_six_ticks_and_the_making_with_leave_nought_and_thirty_two
  · refine ⟨true, ?_⟩
    rw [show classOf p = ⟨1, 1, 0⟩ by simp [classOf, hx, hy]]
    exact from_the_class_one_one_six_ticks_and_the_making_with_leave_nought_and_thirty_two

end APFOne.TubeForm

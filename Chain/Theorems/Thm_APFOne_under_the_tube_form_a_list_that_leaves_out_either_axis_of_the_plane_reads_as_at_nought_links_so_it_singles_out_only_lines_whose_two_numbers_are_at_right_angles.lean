/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFOne_under_the_tube_form_a_list_that_leaves_out_either_axis_of_the_plane_reads_as_at_nought_links_so_it_singles_out_only_lines_whose_two_numbers_are_at_right_angles
title: Under the tube form, a list of steps with no tick along the first axis, or none along the second, leaves at every place the weights the same list leaves at nought links. So it reads a number and its mirror alike, and any line it singles out has its two numbers at right angles
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 12:52 Pacific: "Do closure". Sib's test (MSG_157, relayed by the
 author at 12:09) as typed in pass 278. This seat's scripts outside Lean (12:55 to 13:05 Pacific): words in the
 second and third axes only, and in the first and third only, reach only slopes on the axes, while words in the
 first two axes reach all 129 slopes of height at most three. Built on the turn at each place with its links
 (Sib), the mirror through links (pass 245 and its restatement) and the tube form's links (pass 248).
status: Every statement is about the SUPPLIED quarter-turn one world, one way, under the tube form. Nothing is
 derived from the inputs. The first test, EveryLineSingledOut, stays open.
statement: in words.
 1. A list run through two ways of linking that agree on every axis it ticks along leaves the same field.
 2. Off the second axis the tube form's links are nought; off the first axis they are the links that go with a
    turn at each place, by the count of the place's first coordinate plus one, halved, times its second
    coordinate plus one, halved.
 3. At nought links, a turn of the number held at a place leaves the weight there, and so does its mirror.
 4. So under the tube form a list with no tick along the first axis, or none along the second, leaves at every
    place the weight the same list leaves at nought links, and it reads a number and its mirror alike.
 5. If such a list singles out the line where a times the part with the axis plus b times the part against it
    is nought, with a = a1 + i a2 and b = b1 + i b2, then a1 b1 + a2 b2 is nought: a and b are at right angles.
 6. So a list that singles out the line where the two parts sum to nought ticks along both axes of the plane.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here is a gauge group
 or a field.
-/
import Theorems.Thm_APFOne_a_word_through_links_reads_a_numbers_mirror_as_the_word_through_the_links_turned_over_so_where_every_loop_count_is_nought_or_a_half_turn_no_word_sees_the_mirror
import Definitions.Def_APFOne_TheFirstTestOfEffectSaturationUnderTheTubeFormAtAPlace

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFOne.TubeForm.Plane

theorem runThrough_congr (L L' : APFOne.Quarter.LinksQ) : ∀ l : List APFOne.Mirror.OneStep,
    (∀ k, APFOne.Mirror.OneStep.tick k ∈ l → L k = L' k) →
    ∀ ψ : V3 → Num4, APFOne.Mirror.runThrough L l ψ = APFOne.Mirror.runThrough L' l ψ := by
  intro l
  induction l with
  | nil => intro _ ψ; rfl
  | cons st l ih =>
    intro h ψ
    have h' : ∀ k, APFOne.Mirror.OneStep.tick k ∈ l → L k = L' k :=
      fun k hk => h k (List.mem_cons.2 (Or.inr hk))
    cases st with
    | tick k =>
      simp only [APFOne.Mirror.runThrough]
      rw [h k (List.mem_cons.2 (Or.inl rfl))]
      exact ih h' _
    | make q s =>
      simp only [APFOne.Mirror.runThrough]
      exact ih h' _
    | knock =>
      simp only [APFOne.Mirror.runThrough]
      exact ih h' _

theorem tube_off_the_second_axis (k : Fin 3) (hk : k ≠ 1) : tubeFormLinks k = fun _ => 0 := by
  funext p
  simp [tubeFormLinks, hk]

theorem half_step (y : ℤ) : (y + 1 + 1) / 2 - (y + 1) / 2 = if y % 2 = 0 then 1 else 0 := by
  split_ifs with h <;> omega

theorem tube_off_the_first_axis : ∃ g : V3 → ZMod 4, ∀ k : Fin 3, k ≠ 0 →
    tubeFormLinks k = APFOne.Quarter.turnLinksAll g (fun _ _ => 0) k := by
  refine ⟨fun p => (((p.x + 1) / 2 * ((p.y + 1) / 2) : ℤ) : ZMod 4), ?_⟩
  have key : ∀ k : Fin 3, k ≠ 0 → k = 1 ∨ k = 2 := by decide
  intro k hk
  rcases key k hk with rfl | rfl
  · funext p
    show tubeFormLinks 1 p = 0 + ((((p.x + 1) / 2 * ((p.y + 1 + 1) / 2)) : ℤ) : ZMod 4) -
      ((((p.x + 1) / 2 * ((p.y + 1) / 2)) : ℤ) : ZMod 4)
    have e : (p.x + 1) / 2 * ((p.y + 1 + 1) / 2) - (p.x + 1) / 2 * ((p.y + 1) / 2) =
        (p.x + 1) / 2 * (if p.y % 2 = 0 then 1 else 0) := by
      rw [← half_step]; ring
    rw [zero_add, ← Int.cast_sub, e]
    simp only [tubeFormLinks, true_and]
    split_ifs <;> simp
  · funext p
    show tubeFormLinks 2 p = 0 + ((((p.x + 1) / 2 * ((p.y + 1) / 2)) : ℤ) : ZMod 4) -
      ((((p.x + 1) / 2 * ((p.y + 1) / 2)) : ℤ) : ZMod 4)
    simp [tubeFormLinks]

theorem onlyAt_turned (g : V3 → ZMod 4) (p : V3) (v : Num4) :
    onlyAt p v = turnAtEach g (onlyAt p (iPow (-g p) v)) := by
  funext q
  by_cases h : q = p
  · subst h
    simp only [turnAtEach, onlyAt, if_true]
    rw [← iPow_add, add_neg_cancel]
    rfl
  · simp only [turnAtEach, onlyAt, h, if_false, iPow_zero_num]

theorem at_nought_links_a_turn_of_the_number_leaves_the_weight (l : List APFOne.Mirror.OneStep) (s : Bool)
    (p : V3) (c : ZMod 4) (v : Num4) :
    recordWeightAt (fun _ _ => 0) l s p (iPow c v) = recordWeightAt (fun _ _ => 0) l s p v := by
  have e : APFOne.Quarter.turnLinksAll (fun _ => c) (fun _ _ => (0 : ZMod 4)) = fun _ _ => 0 := by
    funext k
    exact turnLinks_const k c _
  have h := APFOne.Mirror.runThrough_turned (fun _ => c) (fun _ _ => 0) l (onlyAt p v)
  rw [e] at h
  have e2 : onlyAt p (iPow c v) = turnAtEach (fun _ => c) (onlyAt p v) := by
    funext q
    by_cases hq : q = p
    · subst hq; simp [turnAtEach, onlyAt]
    · simp [turnAtEach, onlyAt, hq, iPow_zero_num]
  unfold recordWeightAt
  rw [e2, h]
  simp only [turnAtEach]
  rw [← iPow_partOn, APFOne.Quarter.iPow_keeps_the_weight]

theorem at_nought_links_every_list_reads_a_number_and_its_mirror_alike (l : List APFOne.Mirror.OneStep)
    (s : Bool) (p : V3) (v : Num4) :
    recordWeightAt (fun _ _ => 0) l s p (APFOne.Mirror.mirrorNum v) = recordWeightAt (fun _ _ => 0) l s p v := by
  have hneg : APFOne.Mirror.negLinks (fun _ _ => (0 : ZMod 4)) = fun _ _ => 0 := by
    funext k q
    simp [APFOne.Mirror.negLinks]
  have e : onlyAt p (APFOne.Mirror.mirrorNum v) =
      APFOne.Mirror.mirror (-((p.x + p.y + p.z : ℤ) : ZMod 4)) (onlyAt p v) := by
    funext q
    by_cases hq : q = p
    · subst hq
      simp only [APFOne.Mirror.mirror, onlyAt, if_true, neg_add_cancel]
      rfl
    · simp only [APFOne.Mirror.mirror, onlyAt, hq, if_false, APFOne.Mirror.mirrorNum_zero, iPow_zero_num]
  unfold recordWeightAt
  rw [e, APFOne.Mirror.runThrough_mirror, hneg]
  simp only [APFOne.Mirror.mirror]
  rw [APFOne.Mirror.partOn_iPow_mirrorNum, APFOne.Quarter.iPow_keeps_the_weight, APFOne.Mirror.weight_mirrorNum]

theorem with_no_tick_along_the_second_axis_the_tube_form_reads_as_nought_links (l : List APFOne.Mirror.OneStep)
    (hl : ∀ st ∈ l, st ≠ APFOne.Mirror.OneStep.tick 1) (s : Bool) (p : V3) (v : Num4) :
    recordWeightAt tubeFormLinks l s p v = recordWeightAt (fun _ _ => 0) l s p v := by
  unfold recordWeightAt
  rw [runThrough_congr tubeFormLinks (fun _ _ => 0) l (fun k hk => tube_off_the_second_axis k
    (fun h1 => hl _ hk (by rw [h1])))]

theorem with_no_tick_along_the_first_axis_the_tube_form_reads_as_nought_links (l : List APFOne.Mirror.OneStep)
    (hl : ∀ st ∈ l, st ≠ APFOne.Mirror.OneStep.tick 0) (s : Bool) (p : V3) (v : Num4) :
    recordWeightAt tubeFormLinks l s p v = recordWeightAt (fun _ _ => 0) l s p v := by
  obtain ⟨g, hg⟩ := tube_off_the_first_axis
  have e1 := runThrough_congr tubeFormLinks (APFOne.Quarter.turnLinksAll g (fun _ _ => 0)) l
    (fun k hk => hg k (fun h0 => hl _ hk (by rw [h0])))
  have e2 : recordWeightAt tubeFormLinks l s p v = recordWeightAt (fun _ _ => 0) l s p (iPow (-g p) v) := by
    unfold recordWeightAt
    rw [onlyAt_turned g p v, e1, APFOne.Mirror.runThrough_turned]
    simp only [turnAtEach]
    rw [← iPow_partOn, APFOne.Quarter.iPow_keeps_the_weight]
  rw [e2, at_nought_links_a_turn_of_the_number_leaves_the_weight]

theorem a_list_that_leaves_out_either_axis_of_the_plane_reads_a_number_and_its_mirror_alike
    (l : List APFOne.Mirror.OneStep)
    (hl : (∀ st ∈ l, st ≠ APFOne.Mirror.OneStep.tick 0) ∨ (∀ st ∈ l, st ≠ APFOne.Mirror.OneStep.tick 1))
    (s : Bool) (p : V3) (v : Num4) :
    recordWeightAt tubeFormLinks l s p (APFOne.Mirror.mirrorNum v) = recordWeightAt tubeFormLinks l s p v := by
  rcases hl with hl | hl
  · rw [with_no_tick_along_the_first_axis_the_tube_form_reads_as_nought_links l hl,
      with_no_tick_along_the_first_axis_the_tube_form_reads_as_nought_links l hl,
      at_nought_links_every_list_reads_a_number_and_its_mirror_alike]
  · rw [with_no_tick_along_the_second_axis_the_tube_form_reads_as_nought_links l hl,
      with_no_tick_along_the_second_axis_the_tube_form_reads_as_nought_links l hl,
      at_nought_links_every_list_reads_a_number_and_its_mirror_alike]

theorem a_list_that_leaves_out_either_axis_of_the_plane_singles_out_only_lines_at_right_angles
    (l : List APFOne.Mirror.OneStep)
    (hl : (∀ st ∈ l, st ≠ APFOne.Mirror.OneStep.tick 0) ∨ (∀ st ∈ l, st ≠ APFOne.Mirror.OneStep.tick 1))
    (s : Bool) (p : V3) (a1 a2 b1 b2 : ℤ)
    (h : ∀ v : Num4, recordWeightAt tubeFormLinks l s p v = 0 ↔ FirstTest.OnLine a1 a2 b1 b2 v) :
    a1 * b1 + a2 * b2 = 0 := by
  have h0 : FirstTest.OnLine a1 a2 b1 b2 ⟨b1, b2, -a1, -a2⟩ := by
    constructor <;> ring
  have h1 := (h _).1 (by
    rw [a_list_that_leaves_out_either_axis_of_the_plane_reads_a_number_and_its_mirror_alike l hl]
    exact (h _).2 h0)
  simp only [FirstTest.OnLine, APFOne.Mirror.mirrorNum] at h1
  linarith [h1.1]

theorem a_list_that_singles_out_where_the_two_parts_sum_to_nought_ticks_along_both_axes_of_the_plane
    (l : List APFOne.Mirror.OneStep) (s : Bool) (p : V3)
    (h : ∀ v : Num4, recordWeightAt tubeFormLinks l s p v = 0 ↔ FirstTest.OnLine 1 0 1 0 v) :
    APFOne.Mirror.OneStep.tick 0 ∈ l ∧ APFOne.Mirror.OneStep.tick 1 ∈ l := by
  constructor
  · by_contra hc
    have := a_list_that_leaves_out_either_axis_of_the_plane_singles_out_only_lines_at_right_angles l
      (Or.inl (fun st hst heq => hc (heq ▸ hst))) s p 1 0 1 0 h
    norm_num at this
  · by_contra hc
    have := a_list_that_leaves_out_either_axis_of_the_plane_singles_out_only_lines_at_right_angles l
      (Or.inr (fun st hst heq => hc (heq ▸ hst))) s p 1 0 1 0 h
    norm_num at this

end APFOne.TubeForm.Plane

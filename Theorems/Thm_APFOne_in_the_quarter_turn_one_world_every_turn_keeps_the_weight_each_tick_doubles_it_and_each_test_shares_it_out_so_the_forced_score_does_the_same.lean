/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_in_the_quarter_turn_one_world_every_turn_keeps_the_weight_each_tick_doubles_it_and_each_test_shares_it_out_so_the_forced_score_does_the_same
title: The K2 hinge carried into the world. In the quarter-turn one world, every turn made place by place and the coupled step's turn keep the weight of what is held; each way's tick through any links doubles the weight of a field held at finitely many places, so every share of it is kept; and each making shares the weight of what it tests out over its outcomes. So the score Sib's hinge forces does the same
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 08:41 Pacific: "proceed", to the hinge done with Sib. Sib's
 notes of 08:00 (what remains for K2) and 08:21 (the hinge, typed), and her two files of the hinge, carried
 byte for byte and compiled here. Sib's tick through links. The quarter-turn one world of pass 237.
status: Every statement is about the SUPPLIED quarter-turn one world. Nothing is derived from the inputs. The
 forced score on a joint rests on Sib's named hypotheses, the product rule among them, which is supplied and
 not derived. Nothing here says the weight, or any score, is a probability.
statement: in words.
 1. A way's number's weight is the part with its axis and the part against it. A quarter turn keeps each
    part. The relay of a number weighs twice the number, the two parts together. A joint with its ways
    exchanged weighs what the joint weighs.
 2. Where a field of numbers is nought off a finite set of places, its values from behind, and from ahead,
    summed over the places next to that set, are its values summed over the set.
 3. The field rule through any links doubles the weight of such a field.
 4. Each way's tick through any links doubles the weight of a field of joints held at finitely many places of
    that way, at each place of the other way.
 5. Every turn made place by place, of either way, keeps the weight of the joint at every pair of places,
    and the coupled step's turn keeps it too.
 6. Each way's two makings share the weight of a joint out over their outcomes, and so do the two sides of
    the mark of the pair. So the test of where the first way is and on which side shares the weight of a
    column out over its outcomes.
 7. With a score that meets Sib's conditions on a joint, the product rule among them, every turn keeps the
    score of the joint at a place, each tick doubles the score of a column, and each way's two makings share
    it out.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_a_way_turned_place_by_place_with_its_links_carries_every_word_at_even_links_it_is_the_one_world_and_the_sign_is_its_even_case
import Theorems.Thm_APFSib_K1s_score_carried_over_a_ways_number_is_forced_to_be_the_weight_and_adds_over_a_tests_outcomes_while_on_a_joint_K1_adds_where_the_weight_multiplies

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.Quarter

/-- 1. A way's number's weight is the part with its axis and the part against it. -/
theorem weight_parts (q : Num4) : weight q = (q.r ^ 2 + q.x ^ 2) + (q.y ^ 2 + q.z ^ 2) := by
  simp only [weight]; ring

theorem a_quarter_turn_keeps_each_part (q : Num4) :
    (APFSib.Links.iTurn q).r ^ 2 + (APFSib.Links.iTurn q).x ^ 2 = q.r ^ 2 + q.x ^ 2 ∧
      (APFSib.Links.iTurn q).y ^ 2 + (APFSib.Links.iTurn q).z ^ 2 = q.y ^ 2 + q.z ^ 2 := by
  rw [APFSib.Links.iTurn_apply]; constructor <;> ring

theorem turns_keep_each_part (m : ℕ) : ∀ q : Num4,
    (APFSib.Links.iTurn^[m] q).r ^ 2 + (APFSib.Links.iTurn^[m] q).x ^ 2 = q.r ^ 2 + q.x ^ 2 ∧
      (APFSib.Links.iTurn^[m] q).y ^ 2 + (APFSib.Links.iTurn^[m] q).z ^ 2 = q.y ^ 2 + q.z ^ 2 := by
  induction m with
  | zero => intro q; exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro q
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := a_quarter_turn_keeps_each_part (APFSib.Links.iTurn^[m] q)
    exact ⟨h1.trans (ih q).1, h2.trans (ih q).2⟩

theorem iPow_keeps_each_part (n : ZMod 4) (q : Num4) :
    (APFSib.Links.iPow n q).r ^ 2 + (APFSib.Links.iPow n q).x ^ 2 = q.r ^ 2 + q.x ^ 2 ∧
      (APFSib.Links.iPow n q).y ^ 2 + (APFSib.Links.iPow n q).z ^ 2 = q.y ^ 2 + q.z ^ 2 :=
  turns_keep_each_part n.val q

theorem the_relay_weighs_twice (q : Num4) :
    ((APFPaper6.MarkWorld.relay q).r ^ 2 + (APFPaper6.MarkWorld.relay q).x ^ 2) +
      ((APFPaper6.MarkWorld.relay q).y ^ 2 + (APFPaper6.MarkWorld.relay q).z ^ 2) = 2 * weight q := by
  simp only [APFPaper6.MarkWorld.relay, weight]; ring

theorem jweight_swapJ (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWays.jweight (APFPaper6.TwoWaysGrid.swapJ J) = APFPaper6.TwoWays.jweight J := by
  simp only [APFPaper6.TwoWays.jweight, APFPaper6.TwoWaysGrid.swapJ, weight]; ring

/-- 2. Values from behind, and from ahead, summed over the places next to a finite set. -/
theorem summed_from_behind_over_the_places_next (k : Fin 3) (S : Finset V3) (f : V3 → ℤ)
    (hf : ∀ p, p ∉ S → f p = 0) :
    ∑ a ∈ S.image (APFPaper6.MarkGrid.ahead k) ∪ S.image (APFPaper6.MarkGrid.behind k),
        f (APFPaper6.MarkGrid.behind k a) = ∑ p ∈ S, f p := by
  have hinj : Set.InjOn (APFPaper6.MarkGrid.ahead k) S := fun a _ b _ h => by
    have := congrArg (APFPaper6.MarkGrid.behind k) h
    rwa [APFPaper6.MarkGrid.the_place_behind_the_place_ahead,
      APFPaper6.MarkGrid.the_place_behind_the_place_ahead] at this
  rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := S.image (APFPaper6.MarkGrid.behind k)))
    (fun a _ ha => hf _ (fun h => ha (Finset.mem_image.mpr ⟨_, h, APFSib.Links.ahead_behind k a⟩))),
    Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun p _ => by rw [APFPaper6.MarkGrid.the_place_behind_the_place_ahead]

theorem summed_from_ahead_over_the_places_next (k : Fin 3) (S : Finset V3) (f : V3 → ℤ)
    (hf : ∀ p, p ∉ S → f p = 0) :
    ∑ a ∈ S.image (APFPaper6.MarkGrid.ahead k) ∪ S.image (APFPaper6.MarkGrid.behind k),
        f (APFPaper6.MarkGrid.ahead k a) = ∑ p ∈ S, f p := by
  have hinj : Set.InjOn (APFPaper6.MarkGrid.behind k) S := fun a _ b _ h => by
    have := congrArg (APFPaper6.MarkGrid.ahead k) h
    rwa [APFSib.Links.ahead_behind, APFSib.Links.ahead_behind] at this
  rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := S.image (APFPaper6.MarkGrid.ahead k)))
    (fun a _ ha => hf _ (fun h => ha (Finset.mem_image.mpr ⟨_, h,
      APFPaper6.MarkGrid.the_place_behind_the_place_ahead k a⟩))),
    Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun p _ => by rw [APFSib.Links.ahead_behind]

/-- 3. The field rule through any links doubles the weight of a field held at finitely many places. -/
theorem the_field_rule_through_any_links_doubles_the_weight (k : Fin 3) (lnk : V3 → ZMod 4)
    (ψ : V3 → Num4) (S : Finset V3) (hS : ∀ p, p ∉ S → ψ p = ⟨0, 0, 0, 0⟩) :
    ∑ a ∈ S.image (APFPaper6.MarkGrid.ahead k) ∪ S.image (APFPaper6.MarkGrid.behind k),
        weight (APFSib.Links.tickThrough k lnk ψ a) = 2 * ∑ p ∈ S, weight (ψ p) := by
  have e : ∀ a, weight (APFSib.Links.tickThrough k lnk ψ a) =
      ((APFPaper6.MarkWorld.relay (ψ (APFPaper6.MarkGrid.behind k a))).r ^ 2 +
        (APFPaper6.MarkWorld.relay (ψ (APFPaper6.MarkGrid.behind k a))).x ^ 2) +
      ((APFPaper6.MarkWorld.relay (ψ (APFPaper6.MarkGrid.ahead k a))).y ^ 2 +
        (APFPaper6.MarkWorld.relay (ψ (APFPaper6.MarkGrid.ahead k a))).z ^ 2) := by
    intro a
    rw [weight_parts]
    exact congrArg₂ (· + ·) (iPow_keeps_each_part _ _).1 (iPow_keeps_each_part _ _).2
  have h0 : ∀ p, p ∉ S → APFPaper6.MarkWorld.relay (ψ p) = ⟨0, 0, 0, 0⟩ := fun p hp => by
    rw [hS p hp]; rfl
  rw [Finset.sum_congr rfl (fun a _ => e a), Finset.sum_add_distrib]
  rw [summed_from_behind_over_the_places_next k S
      (fun p => (APFPaper6.MarkWorld.relay (ψ p)).r ^ 2 + (APFPaper6.MarkWorld.relay (ψ p)).x ^ 2)
      (fun p hp => by simp [h0 p hp]),
    summed_from_ahead_over_the_places_next k S
      (fun p => (APFPaper6.MarkWorld.relay (ψ p)).y ^ 2 + (APFPaper6.MarkWorld.relay (ψ p)).z ^ 2)
      (fun p hp => by simp [h0 p hp]),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => the_relay_weighs_twice (ψ p)

/-- 4. The first way's tick through any links doubles the weight of each column held at finitely many
places. -/
theorem the_first_ways_tick_through_any_links_doubles_the_weight (k : Fin 3) (lnk : V3 → ZMod 4)
    (Ψ : APFPaper6.TwoWaysGrid.JField) (q : V3) (S : Finset V3)
    (hS : ∀ p, p ∉ S → Ψ p q = APFPaper6.TwoWaysGrid.zeroJ) :
    ∑ a ∈ S.image (APFPaper6.MarkGrid.ahead k) ∪ S.image (APFPaper6.MarkGrid.behind k),
        APFPaper6.TwoWays.jweight (APFSib.Links.tickFirstThrough k lnk Ψ a q) =
      2 * ∑ p ∈ S, APFPaper6.TwoWays.jweight (Ψ p q) := by
  have e : ∀ a, APFPaper6.TwoWays.jweight (APFSib.Links.tickFirstThrough k lnk Ψ a q) =
      weight (APFSib.Links.tickThrough k lnk (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).1) a) +
        weight (APFSib.Links.tickThrough k lnk (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).2) a) := by
    intro a
    show APFPaper6.TwoWays.jweight (APFPaper6.TwoWaysGrid.swapJ _) = _
    rw [jweight_swapJ]; rfl
  rw [Finset.sum_congr rfl (fun a _ => e a), Finset.sum_add_distrib]
  rw [the_field_rule_through_any_links_doubles_the_weight k lnk _ S (fun p hp => by rw [hS p hp]; rfl),
    the_field_rule_through_any_links_doubles_the_weight k lnk _ S (fun p hp => by rw [hS p hp]; rfl),
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by rw [← jweight_swapJ (Ψ p q)]; rfl

/-- The second way's tick through any links doubles the weight of each row held at finitely many places. -/
theorem the_second_ways_tick_through_any_links_doubles_the_weight (k : Fin 3) (lnk : V3 → ZMod 4)
    (Ψ : APFPaper6.TwoWaysGrid.JField) (p : V3) (S : Finset V3)
    (hS : ∀ q, q ∉ S → Ψ p q = APFPaper6.TwoWaysGrid.zeroJ) :
    ∑ a ∈ S.image (APFPaper6.MarkGrid.ahead k) ∪ S.image (APFPaper6.MarkGrid.behind k),
        APFPaper6.TwoWays.jweight (APFSib.Links.tickSecondThrough k lnk Ψ p a) =
      2 * ∑ q ∈ S, APFPaper6.TwoWays.jweight (Ψ p q) := by
  have e : ∀ a, APFPaper6.TwoWays.jweight (APFSib.Links.tickSecondThrough k lnk Ψ p a) =
      weight (APFSib.Links.tickThrough k lnk (fun q' => (Ψ p q').1) a) +
        weight (APFSib.Links.tickThrough k lnk (fun q' => (Ψ p q').2) a) := fun _ => rfl
  rw [Finset.sum_congr rfl (fun a _ => e a), Finset.sum_add_distrib]
  rw [the_field_rule_through_any_links_doubles_the_weight k lnk _ S (fun q hq => by rw [hS q hq]; rfl),
    the_field_rule_through_any_links_doubles_the_weight k lnk _ S (fun q hq => by rw [hS q hq]; rfl),
    ← mul_add, ← Finset.sum_add_distrib]
  rfl

/-- 5. Every turn made place by place keeps the weight of the joint at every pair of places. -/
theorem iPow_keeps_the_weight (n : ZMod 4) (q : Num4) : weight (APFSib.Links.iPow n q) = weight q := by
  rw [weight_parts, weight_parts]
  exact congrArg₂ (· + ·) (iPow_keeps_each_part n q).1 (iPow_keeps_each_part n q).2

theorem every_turn_made_place_by_place_keeps_the_weight (w : Bool) (g : V3 → ZMod 4)
    (Ψ : APFPaper6.TwoWaysGrid.JField) (p q : V3) :
    APFPaper6.TwoWays.jweight (turnWay w g Ψ p q) = APFPaper6.TwoWays.jweight (Ψ p q) := by
  cases w
  · rw [turnWay_false]
    show weight (APFSib.Links.iPow _ (Ψ p q).1) + weight (APFSib.Links.iPow _ (Ψ p q).2) = _
    rw [iPow_keeps_the_weight, iPow_keeps_the_weight]; rfl
  · rw [turnWay_true]
    show weight (APFSib.Links.iPow _ (Ψ p q).1) + weight (APFSib.Links.iPow _ (Ψ p q).2) = _
    rw [iPow_keeps_the_weight, iPow_keeps_the_weight]; rfl

theorem the_coupled_steps_turn_keeps_the_weight (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWays.jweight (APFOne.turnJ J) = APFPaper6.TwoWays.jweight J := by
  have hi : ∀ q : Num4, turnInPlace APFOne.uTurn q = APFSib.Links.iTurn q := fun q =>
    ((APFSib.Links.the_turn_by_the_one_worlds_unit_is_the_common_quarter_turn q).1).symm
  show weight (turnInPlace APFOne.uTurn J.1) + weight (turnInPlace APFOne.uTurn J.2) = _
  rw [hi, hi, APFSib.Links.a_quarter_turn_keeps_the_weight, APFSib.Links.a_quarter_turn_keeps_the_weight]; rfl

/-- 6. Each way's two makings, and the two sides of the mark of the pair, share the weight out. -/
theorem each_test_shares_the_weight_of_a_joint_out (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWays.jweight (APFPaper6.TwoWays.gainFirst true J) +
        APFPaper6.TwoWays.jweight (APFPaper6.TwoWays.gainFirst false J) = APFPaper6.TwoWays.jweight J ∧
      APFPaper6.TwoWays.jweight (APFPaper6.TwoWays.gainSecond true J) +
        APFPaper6.TwoWays.jweight (APFPaper6.TwoWays.gainSecond false J) = APFPaper6.TwoWays.jweight J ∧
      APFPaper6.TwoWays.jweight (APFPaper6.TwoWaysGrid.gainPair true J) +
        APFPaper6.TwoWays.jweight (APFPaper6.TwoWaysGrid.gainPair false J) = APFPaper6.TwoWays.jweight J := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [APFPaper6.TwoWays.jweight, APFPaper6.TwoWays.gainFirst, APFPaper6.TwoWays.gainSecond,
      APFPaper6.TwoWaysGrid.gainPair, APFPaper6.MarkWorld.partOn, weight] <;> ring

theorem the_test_of_where_the_first_way_is_and_on_which_side_shares_a_column_out
    (Ψ : APFPaper6.TwoWaysGrid.JField) (q : V3) (S : Finset V3) :
    ∑ p ∈ S, (APFPaper6.TwoWays.jweight (APFPaper6.TwoWaysGrid.madeFirstF p true Ψ p q) +
        APFPaper6.TwoWays.jweight (APFPaper6.TwoWaysGrid.madeFirstF p false Ψ p q)) =
      ∑ p ∈ S, APFPaper6.TwoWays.jweight (Ψ p q) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [APFPaper6.TwoWaysGrid.madeFirstF, if_true]
  exact (each_test_shares_the_weight_of_a_joint_out (Ψ p q)).1

/-- 7. With a score that meets Sib's conditions on a joint, the same. -/
theorem with_the_forced_score_turns_keep_it_ticks_double_it_and_tests_share_it_out
    (G : Fin 8 → Fin 8 → ℝ) (c : ℝ) (hS : APFSib.Score.Symm8 G)
    (hJ : APFSib.Score.KeptByTheCommonQuarterTurn8 G) (hA : APFSib.Score.CornersApart8 G)
    (hU : APFSib.Score.CornerUnits8 G c) :
    (∀ (w : Bool) (g : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) (p q : V3),
      APFSib.Score.form8 G (turnWay w g Ψ p q) (turnWay w g Ψ p q) = APFSib.Score.form8 G (Ψ p q) (Ψ p q)) ∧
    (∀ (k : Fin 3) (lnk : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) (q : V3) (S : Finset V3),
      (∀ p, p ∉ S → Ψ p q = APFPaper6.TwoWaysGrid.zeroJ) →
      ∑ a ∈ S.image (APFPaper6.MarkGrid.ahead k) ∪ S.image (APFPaper6.MarkGrid.behind k),
          APFSib.Score.form8 G (APFSib.Links.tickFirstThrough k lnk Ψ a q)
            (APFSib.Links.tickFirstThrough k lnk Ψ a q) =
        2 * ∑ p ∈ S, APFSib.Score.form8 G (Ψ p q) (Ψ p q)) ∧
    (∀ J : APFPaper6.TwoWays.Joint2,
      APFSib.Score.form8 G (APFPaper6.TwoWays.gainFirst true J) (APFPaper6.TwoWays.gainFirst true J) +
          APFSib.Score.form8 G (APFPaper6.TwoWays.gainFirst false J) (APFPaper6.TwoWays.gainFirst false J) =
        APFSib.Score.form8 G J J) := by
  have hf := APFSib.Score.on_a_joint_with_itself_the_forced_score_is_c_times_its_weight G c hS hJ hA hU
  refine ⟨fun w g Ψ p q => by rw [hf, hf, every_turn_made_place_by_place_keeps_the_weight],
    fun k lnk Ψ q S hS' => ?_, fun J => by
      rw [hf, hf, hf, ← mul_add]
      congr 1
      exact_mod_cast (each_test_shares_the_weight_of_a_joint_out J).1⟩
  simp only [hf, ← Finset.mul_sum]
  have h := the_first_ways_tick_through_any_links_doubles_the_weight k lnk Ψ q S hS'
  have h' : (∑ a ∈ S.image (APFPaper6.MarkGrid.ahead k) ∪ S.image (APFPaper6.MarkGrid.behind k),
      ((APFPaper6.TwoWays.jweight (APFSib.Links.tickFirstThrough k lnk Ψ a q) : ℤ) : ℝ)) =
      2 * ∑ p ∈ S, ((APFPaper6.TwoWays.jweight (Ψ p q) : ℤ) : ℝ) := by exact_mod_cast h
  rw [h']; ring

end APFOne.Quarter

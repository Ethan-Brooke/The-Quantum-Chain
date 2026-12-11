/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_the_x_reading_every_branch_through_any_links_rank_one_with_its_post_vector_a_quarter_coin_at_every_class_from_every_context_and_each_branch_reads_along_one_axis
title: The x-reading, every branch. The pair's mark at p with the carrier there holding v and the partner holding w,
 then a tick of each way along any axis through any links: at every pair of places, each of the joint's four parts is
 nought but at one of four pairs, so there are eight branches (the mark's side by the two ways' places), each of rank
 one, with the carrier's post-number a phase times a row on its number and its side fixed by its place. From every
 context at every class of place, four ticks from a unit number leave a quarter coin, parts of length one a quarter
 turn apart or opposite; with such a partner every branch reads along Py(v) or Py(-v) for one v, and the eight rows'
 squares sum to eight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 11:06 Pacific: "check it out and then let's proceed". This seat's NOTE
 of 10:34 (the fragment designed), section 3, the reading row ("Post-vectors: by hand"), and section 5 item 2; MSG_227
 and the builder's MSG_229 (the split agreed). The x-reading as grouped weights (this seat's one-world file,
 the_x_reading_through_each_ways_own_links, row 136, and APFSib.WorldsWords: first_with, first_against, made_at,
 same_parts, opp_parts, pair_tt to pair_ff); the fragment's reading hypothesis (fragment_meets_the_step_laws, hR, row
 145) and the steering limit's Py, form and PCf; the builder's axesFrom (pass 290) and the form of his coins (pass
 293); this seat's symmetry file of 11:00 (one class place serves its whole class). An exact search outside Lean
 (scripts/quarter_coins_at_class.py) found the twelve coins first; here they are typed.
status: Theorems about the joint after the pair's mark and a tick of each way, through any links, and about two by
 two complex matrices. The coins are under the tube form. Nothing is derived from the inputs.
statement: in words.
 1. (second_with, second_against) The second way's tick at any place, read from the place behind on the side with
    the axis and from the place ahead on the side against.
 2. (xr_tt, xr_ft, xr_tf, xr_ff) After the pair's mark at p on any joint, a tick of the first way along k1 through
    l1 and a tick of the second along k2 through l2, at every pair of places (r, q): the part with the first way on
    its side with the axis and the second on its side with is nought unless r and q are both ahead of p, and there a
    named phase times a named combination of the four parts the mark kept; likewise the other three parts at
    (ahead, behind), (behind, ahead) and (behind, behind).
 3. (start_same, start_opp, branch_same_AA to branch_opp_BB) With the carrier at p holding v and the partner there
    holding w, all four parts at each of the eight branches: one is the phase times v's parts against w's
    (vt A - vf B, vt A + vf B on the same side; i(vt B + vf A), -i(vt B - vf A) on opposite sides, and so on), and
    the other three are nought.
 4. (axes_0 to axes_2, quarter_coin_cK_xy0, quarter_coin_cK_xy0_quarter) From each context K and at each of the four
    class places, four ticks along axesFrom K 4 from the unit number with the axis at a named place leave a named
    number, by computation; its two parts have norm one, and conj(P) Q is 1, -1, i or -i.
 5. (form_top, form_bottom, real_of_PCf, shape_top, shape_bottom) For c times the matrix with top row (a, b), a and
    b of length one, and every F real in the form: its sandwich of F is twice |c|^2 times F's form on the top unit
    vector, times Py(conj a b); the same for the bottom row and the bottom unit vector.
    (Py_add_neg, rowsq_top, rowsq_bottom, the_eight_rows_sum_to_eight) Py(v) + Py(-v) is one, and the squares of the
    eight rows (A, -B), (A, B) at the top and bottom, (B, A), (B, -A) at the top and bottom, sum to eight.
    (quarter_conj, every_row_reads_along_one_axis) For conj(A) B one of 1, -1, i, -i, every such row times any c
    reads along Py(conj(A) B) or Py(-conj(A) B).
 6. (post_same_AA to post_opp_BB) At each branch the carrier's two parts, with the partner on the side its place
    fixes, are the branch's phase times its row applied to v's two parts.
note: With 3, 5 and 6, the x-reading with a partner of parts A, B of length one is an instrument of eight branches,
 each c_j R_j with |c_j| = 1/sqrt 8 once divided by the square root of its total weight 8, the R_j the eight rows;
 the operators' squares sum to one (5), each branch ends with the carrier one step on along k1, its post-vector the
 unit vector of the side its place fixes, and reads every effect F as one quarter of F's form there times Py(v) or
 Py(-v) (5). That is the reading hypothesis hR of fragment_meets_the_step_laws, branch for branch, with wR = 1/4 and
 four branches of each sign, once the partner holds a quarter coin (4): it is found at every class from every
 context, and by the symmetry file at every place. Not typed here: the instrument as a member of the fragment (its
 situations and next situations), which is the join. With the irrational coins of pass 293 as partner, conj(A) B is
 not real or imaginary and the two sides of the mark read along different axes; those coins serve the turn, not the
 reading. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_in_the_one_world_the_pairs_making_and_each_ways_ticks_along_its_next_axis_read_x_exactly_turn_by_an_angle_that_never_comes_back_and_by_a_quarter_turn_about_another_axis
import Definitions.Def_APFOne_AWaysTicksAsAWordOfTheQuarterTurnOneWorldAndTheAxesTheyRunAlong
import Definitions.Def_APFSib_TheSteeringLimitApproachableEffectsOfOneWayAtAPlaceAndTheLawsOfATurnAReadingAndAQuarterTurn
import Theorems.Thm_APFSib_under_the_tube_form_a_move_by_two_along_the_first_axis_is_a_turn_by_the_count_of_row_pairs_so_an_instrument_moved_by_an_even_step_turns_each_branch_by_a_unit_and_effects_agree
set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFSib.XReading
open APFBridge APFSib.WorldsWords
open scoped Matrix

/-! ## 1. The second way's tick at any place -/

theorem second_with (k : Fin 3) (lnk : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) (r q : V3) :
    cpart true (tickSecondThrough k lnk Ψ r q).1 = Complex.I ^ (lnk (behind k q)).val *
      (cpart true (Ψ r (behind k q)).1 + Complex.I * cpart false (Ψ r (behind k q)).1) ∧
    cpart true (tickSecondThrough k lnk Ψ r q).2 = Complex.I ^ (lnk (behind k q)).val *
      (cpart true (Ψ r (behind k q)).2 + Complex.I * cpart false (Ψ r (behind k q)).2) := by
  unfold tickSecondThrough
  exact ⟨by rw [cpart_tick_true], by rw [cpart_tick_true]⟩

theorem second_against (k : Fin 3) (lnk : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) (r q : V3) :
    cpart false (tickSecondThrough k lnk Ψ r q).1 = Complex.I ^ (-(lnk q)).val *
      (cpart true (Ψ r (ahead k q)).1 - Complex.I * cpart false (Ψ r (ahead k q)).1) ∧
    cpart false (tickSecondThrough k lnk Ψ r q).2 = Complex.I ^ (-(lnk q)).val *
      (cpart true (Ψ r (ahead k q)).2 - Complex.I * cpart false (Ψ r (ahead k q)).2) := by
  unfold tickSecondThrough
  exact ⟨by rw [cpart_tick_false], by rw [cpart_tick_false]⟩

theorem behind_eq_iff (k : Fin 3) (r p : V3) : behind k r = p ↔ r = ahead k p :=
  ⟨fun h => by rw [← h, ahead_behind_self], fun h => by rw [h, NoCage.behind_ahead_self]⟩

theorem ahead_eq_iff (k : Fin 3) (r p : V3) : ahead k r = p ↔ r = behind k p :=
  ⟨fun h => by rw [← h, NoCage.behind_ahead_self], fun h => by rw [h, ahead_behind_self]⟩

theorem made_off2 (p : V3) (u : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField) (r q : V3) (h : ¬ (r = p ∧ q = p)) :
    APFPaper6.TwoWaysGrid.madePairF p u Ψ r q = APFPaper6.TwoWaysGrid.zeroJ := by
  simp only [APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, if_neg h]

/-! ## 2. The joint after the x-reading, at every pair of places -/

theorem xr_tt (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (u : Bool) (Φ : APFPaper6.TwoWaysGrid.JField) (r q : V3) :
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p u Φ)) r q).1 =
      if r = ahead k1 p ∧ q = ahead k2 p then
        Complex.I ^ (l2 p).val * (Complex.I ^ (l1 p).val *
          (cpart true (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).1 + Complex.I * cpart true (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).2 +
            Complex.I * cpart false (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).1 - cpart false (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).2))
      else 0 := by
  rw [(second_with k2 l2 _ r q).1, (first_with k1 l1 _ r (behind k2 q)).1, (first_with k1 l1 _ r (behind k2 q)).2]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [NoCage.behind_ahead_self, NoCage.behind_ahead_self, made_at]
    linear_combination (Complex.I ^ (l2 p).val * Complex.I ^ (l1 p).val *
      cpart false (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).2) * Complex.I_mul_I
  · have h' : ¬ (behind k1 r = p ∧ behind k2 q = p) := by rwa [behind_eq_iff, behind_eq_iff]
    rw [made_off2 p u Φ _ _ h']
    simp only [APFPaper6.TwoWaysGrid.zeroJ, zero_parts]
    ring

theorem xr_ft (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (u : Bool) (Φ : APFPaper6.TwoWaysGrid.JField) (r q : V3) :
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p u Φ)) r q).1 =
      if r = ahead k1 p ∧ q = behind k2 p then
        Complex.I ^ (-(l2 (behind k2 p))).val * (Complex.I ^ (l1 p).val *
          (cpart true (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).1 + Complex.I * cpart true (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).2 -
            Complex.I * cpart false (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).1 + cpart false (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).2))
      else 0 := by
  rw [(second_against k2 l2 _ r q).1, (first_with k1 l1 _ r (ahead k2 q)).1, (first_with k1 l1 _ r (ahead k2 q)).2]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [NoCage.behind_ahead_self, ahead_behind_self, made_at]
    linear_combination (-(Complex.I ^ (-(l2 (behind k2 p))).val * Complex.I ^ (l1 p).val *
      cpart false (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).2)) * Complex.I_mul_I
  · have h' : ¬ (behind k1 r = p ∧ ahead k2 q = p) := by rwa [behind_eq_iff, ahead_eq_iff]
    rw [made_off2 p u Φ _ _ h']
    simp only [APFPaper6.TwoWaysGrid.zeroJ, zero_parts]
    ring

theorem xr_tf (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (u : Bool) (Φ : APFPaper6.TwoWaysGrid.JField) (r q : V3) :
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p u Φ)) r q).2 =
      if r = behind k1 p ∧ q = ahead k2 p then
        Complex.I ^ (l2 p).val * (Complex.I ^ (-(l1 (behind k1 p))).val *
          (cpart true (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).1 - Complex.I * cpart true (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).2 +
            Complex.I * cpart false (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).1 + cpart false (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).2))
      else 0 := by
  rw [(second_with k2 l2 _ r q).2, (first_against k1 l1 _ r (behind k2 q)).1, (first_against k1 l1 _ r (behind k2 q)).2]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [NoCage.behind_ahead_self, ahead_behind_self, made_at]
    linear_combination (-(Complex.I ^ (l2 p).val * Complex.I ^ (-(l1 (behind k1 p))).val *
      cpart false (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).2)) * Complex.I_mul_I
  · have h' : ¬ (ahead k1 r = p ∧ behind k2 q = p) := by rwa [ahead_eq_iff, behind_eq_iff]
    rw [made_off2 p u Φ _ _ h']
    simp only [APFPaper6.TwoWaysGrid.zeroJ, zero_parts]
    ring

theorem xr_ff (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (u : Bool) (Φ : APFPaper6.TwoWaysGrid.JField) (r q : V3) :
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p u Φ)) r q).2 =
      if r = behind k1 p ∧ q = behind k2 p then
        Complex.I ^ (-(l2 (behind k2 p))).val * (Complex.I ^ (-(l1 (behind k1 p))).val *
          (cpart true (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).1 - Complex.I * cpart true (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).2 -
            Complex.I * cpart false (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).1 - cpart false (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).2))
      else 0 := by
  rw [(second_against k2 l2 _ r q).2, (first_against k1 l1 _ r (ahead k2 q)).1, (first_against k1 l1 _ r (ahead k2 q)).2]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [ahead_behind_self, ahead_behind_self, made_at]
    linear_combination (Complex.I ^ (-(l2 (behind k2 p))).val * Complex.I ^ (-(l1 (behind k1 p))).val *
      cpart false (APFPaper6.TwoWaysGrid.gainPair u (Φ p p)).2) * Complex.I_mul_I
  · have h' : ¬ (ahead k1 r = p ∧ ahead k2 q = p) := by rwa [ahead_eq_iff, ahead_eq_iff]
    rw [made_off2 p u Φ _ _ h']
    simp only [APFPaper6.TwoWaysGrid.zeroJ, zero_parts]
    ring


/-! ## 3. The eight branches, with the carrier at p holding v and the partner there holding w -/

theorem start_same (p : V3) (v w : Num4) :
    cpart true (APFPaper6.TwoWaysGrid.gainPair true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w) p p)).1 = cpart true v * cpart true w ∧
    cpart true (APFPaper6.TwoWaysGrid.gainPair true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w) p p)).2 = 0 ∧
    cpart false (APFPaper6.TwoWaysGrid.gainPair true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w) p p)).1 = 0 ∧
    cpart false (APFPaper6.TwoWaysGrid.gainPair true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w) p p)).2 = cpart false v * cpart false w := by
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := same_parts (APFPaper6.TwoWays.pairOf v w)
  exact ⟨by rw [h1, pair_tt], h3, h2, by rw [h4, pair_ff]⟩

theorem start_opp (p : V3) (v w : Num4) :
    cpart true (APFPaper6.TwoWaysGrid.gainPair false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w) p p)).1 = 0 ∧
    cpart true (APFPaper6.TwoWaysGrid.gainPair false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w) p p)).2 = cpart false v * cpart true w ∧
    cpart false (APFPaper6.TwoWaysGrid.gainPair false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w) p p)).1 = cpart true v * cpart false w ∧
    cpart false (APFPaper6.TwoWaysGrid.gainPair false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w) p p)).2 = 0 := by
  simp only [APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  obtain ⟨h1, h2, h3, h4⟩ := opp_parts (APFPaper6.TwoWays.pairOf v w)
  exact ⟨h1, by rw [h3, pair_ft], by rw [h2, pair_tf], h4⟩

theorem ahead_ne_behind (k : Fin 3) (p : V3) : ahead k p ≠ behind k p := fun h => behind_ne_ahead k p h.symm



theorem branch_same_AA (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v w : Num4) :
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (ahead k2 p)).1 = Complex.I ^ (l2 p).val * (Complex.I ^ (l1 p).val * (cpart true v * cpart true w - cpart false v * cpart false w)) ∧
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (ahead k2 p)).2 = 0 ∧
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (ahead k2 p)).1 = 0 ∧
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (ahead k2 p)).2 = 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := start_same p v w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [xr_tt, if_pos ⟨rfl, rfl⟩, c1, c2, c3, c4]
    ring
  · rw [xr_tf, if_neg (fun h => ahead_ne_behind k1 p h.1)]
  · rw [xr_ft, if_neg (fun h => ahead_ne_behind k2 p h.2)]
  · rw [xr_ff, if_neg (fun h => ahead_ne_behind k1 p h.1)]

theorem branch_opp_AA (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v w : Num4) :
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (ahead k2 p)).1 = Complex.I ^ (l2 p).val * (Complex.I ^ (l1 p).val * (Complex.I * (cpart true v * cpart false w + cpart false v * cpart true w))) ∧
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (ahead k2 p)).2 = 0 ∧
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (ahead k2 p)).1 = 0 ∧
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (ahead k2 p)).2 = 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := start_opp p v w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [xr_tt, if_pos ⟨rfl, rfl⟩, c1, c2, c3, c4]
    ring
  · rw [xr_tf, if_neg (fun h => ahead_ne_behind k1 p h.1)]
  · rw [xr_ft, if_neg (fun h => ahead_ne_behind k2 p h.2)]
  · rw [xr_ff, if_neg (fun h => ahead_ne_behind k1 p h.1)]

theorem branch_same_AB (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v w : Num4) :
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (behind k2 p)).1 = 0 ∧
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (behind k2 p)).2 = 0 ∧
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (behind k2 p)).1 = Complex.I ^ (-(l2 (behind k2 p))).val * (Complex.I ^ (l1 p).val * (cpart true v * cpart true w + cpart false v * cpart false w)) ∧
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (behind k2 p)).2 = 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := start_same p v w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [xr_tt, if_neg (fun h => (ahead_ne_behind k2 p).symm h.2)]
  · rw [xr_tf, if_neg (fun h => ahead_ne_behind k1 p h.1)]
  · rw [xr_ft, if_pos ⟨rfl, rfl⟩, c1, c2, c3, c4]
    ring
  · rw [xr_ff, if_neg (fun h => ahead_ne_behind k1 p h.1)]

theorem branch_opp_AB (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v w : Num4) :
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (behind k2 p)).1 = 0 ∧
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (behind k2 p)).2 = 0 ∧
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (behind k2 p)).1 = Complex.I ^ (-(l2 (behind k2 p))).val * (Complex.I ^ (l1 p).val * (-(Complex.I * (cpart true v * cpart false w - cpart false v * cpart true w)))) ∧
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (behind k2 p)).2 = 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := start_opp p v w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [xr_tt, if_neg (fun h => (ahead_ne_behind k2 p).symm h.2)]
  · rw [xr_tf, if_neg (fun h => ahead_ne_behind k1 p h.1)]
  · rw [xr_ft, if_pos ⟨rfl, rfl⟩, c1, c2, c3, c4]
    ring
  · rw [xr_ff, if_neg (fun h => ahead_ne_behind k1 p h.1)]

theorem branch_same_BA (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v w : Num4) :
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (ahead k2 p)).1 = 0 ∧
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (ahead k2 p)).2 = Complex.I ^ (l2 p).val * (Complex.I ^ (-(l1 (behind k1 p))).val * (cpart true v * cpart true w + cpart false v * cpart false w)) ∧
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (ahead k2 p)).1 = 0 ∧
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (ahead k2 p)).2 = 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := start_same p v w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [xr_tt, if_neg (fun h => (ahead_ne_behind k1 p).symm h.1)]
  · rw [xr_tf, if_pos ⟨rfl, rfl⟩, c1, c2, c3, c4]
    ring
  · rw [xr_ft, if_neg (fun h => (ahead_ne_behind k1 p).symm h.1)]
  · rw [xr_ff, if_neg (fun h => ahead_ne_behind k2 p h.2)]

theorem branch_opp_BA (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v w : Num4) :
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (ahead k2 p)).1 = 0 ∧
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (ahead k2 p)).2 = Complex.I ^ (l2 p).val * (Complex.I ^ (-(l1 (behind k1 p))).val * (Complex.I * (cpart true v * cpart false w - cpart false v * cpart true w))) ∧
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (ahead k2 p)).1 = 0 ∧
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (ahead k2 p)).2 = 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := start_opp p v w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [xr_tt, if_neg (fun h => (ahead_ne_behind k1 p).symm h.1)]
  · rw [xr_tf, if_pos ⟨rfl, rfl⟩, c1, c2, c3, c4]
    ring
  · rw [xr_ft, if_neg (fun h => (ahead_ne_behind k1 p).symm h.1)]
  · rw [xr_ff, if_neg (fun h => ahead_ne_behind k2 p h.2)]

theorem branch_same_BB (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v w : Num4) :
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (behind k2 p)).1 = 0 ∧
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (behind k2 p)).2 = 0 ∧
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (behind k2 p)).1 = 0 ∧
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (behind k2 p)).2 = Complex.I ^ (-(l2 (behind k2 p))).val * (Complex.I ^ (-(l1 (behind k1 p))).val * (cpart true v * cpart true w - cpart false v * cpart false w)) := by
  obtain ⟨c1, c2, c3, c4⟩ := start_same p v w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [xr_tt, if_neg (fun h => (ahead_ne_behind k1 p).symm h.1)]
  · rw [xr_tf, if_neg (fun h => (ahead_ne_behind k2 p).symm h.2)]
  · rw [xr_ft, if_neg (fun h => (ahead_ne_behind k1 p).symm h.1)]
  · rw [xr_ff, if_pos ⟨rfl, rfl⟩, c1, c2, c3, c4]
    ring

theorem branch_opp_BB (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v w : Num4) :
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (behind k2 p)).1 = 0 ∧
    cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (behind k2 p)).2 = 0 ∧
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (behind k2 p)).1 = 0 ∧
    cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (behind k2 p)).2 = Complex.I ^ (-(l2 (behind k2 p))).val * (Complex.I ^ (-(l1 (behind k1 p))).val * (-(Complex.I * (cpart true v * cpart false w + cpart false v * cpart true w)))) := by
  obtain ⟨c1, c2, c3, c4⟩ := start_opp p v w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [xr_tt, if_neg (fun h => (ahead_ne_behind k1 p).symm h.1)]
  · rw [xr_tf, if_neg (fun h => (ahead_ne_behind k2 p).symm h.2)]
  · rw [xr_ft, if_neg (fun h => (ahead_ne_behind k1 p).symm h.1)]
  · rw [xr_ff, if_pos ⟨rfl, rfl⟩, c1, c2, c3, c4]
    ring


/-! ## 4. A quarter coin at every class from every context -/

theorem w1 : (1 : ZMod 4).val = 1 := rfl
theorem w2 : (2 : ZMod 4).val = 2 := rfl
theorem w3 : (3 : ZMod 4).val = 3 := rfl
theorem wn1 : (-1 : ZMod 4).val = 3 := rfl
theorem wn2 : (-2 : ZMod 4).val = 2 := rfl
theorem wn3 : (-3 : ZMod 4).val = 1 := rfl

theorem iTurn_iterate_zero (k : ℕ) : iTurn^[k] ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ :=
  Function.iterate_fixed (by simp [iTurn, turnInPlace, qmul]) k

theorem axes_0 : APFOne.TicksAsWords.axesFrom 0 4 = [1, 2, 0, 1] := by decide

theorem axes_1 : APFOne.TicksAsWords.axesFrom 1 4 = [2, 0, 1, 2] := by decide

theorem axes_2 : APFOne.TicksAsWords.axesFrom 2 4 = [0, 1, 2, 0] := by decide

/-- From context 0, four ticks from the unit number with the axis at ⟨-1, 0, -1⟩ leave at ⟨0, 0, 0⟩ the parts
0 + (1)i and 1 + (0)i. -/
theorem quarter_coin_c0_000 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 0 4).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨-1, 0, -1⟩ e1) ⟨0, 0, 0⟩ =
      ⟨0, 1, 1, 0⟩ := by
  rw [axes_0]
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, w1, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

theorem quarter_coin_c0_000_quarter :
    Complex.normSq (cpart true (⟨0, 1, 1, 0⟩ : Num4)) = 1 ∧ Complex.normSq (cpart false (⟨0, 1, 1, 0⟩ : Num4)) = 1 ∧
      star (cpart true (⟨0, 1, 1, 0⟩ : Num4)) * cpart false (⟨0, 1, 1, 0⟩ : Num4) = -Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cpart, Complex.normSq_apply]
  · simp [cpart, Complex.normSq_apply]
  · apply Complex.ext <;> simp [cpart, Complex.mul_re, Complex.mul_im]

/-- From context 0, four ticks from the unit number with the axis at ⟨0, 0, -1⟩ leave at ⟨1, 0, 0⟩ the parts
0 + (1)i and 0 + (-1)i. -/
theorem quarter_coin_c0_100 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 0 4).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨0, 0, -1⟩ e1) ⟨1, 0, 0⟩ =
      ⟨0, 1, 0, -1⟩ := by
  rw [axes_0]
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, w1, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

theorem quarter_coin_c0_100_quarter :
    Complex.normSq (cpart true (⟨0, 1, 0, -1⟩ : Num4)) = 1 ∧ Complex.normSq (cpart false (⟨0, 1, 0, -1⟩ : Num4)) = 1 ∧
      star (cpart true (⟨0, 1, 0, -1⟩ : Num4)) * cpart false (⟨0, 1, 0, -1⟩ : Num4) = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cpart, Complex.normSq_apply]
  · simp [cpart, Complex.normSq_apply]
  · apply Complex.ext <;> simp [cpart, Complex.mul_re, Complex.mul_im]

/-- From context 0, four ticks from the unit number with the axis at ⟨-1, 1, -1⟩ leave at ⟨0, 1, 0⟩ the parts
0 + (1)i and 1 + (0)i. -/
theorem quarter_coin_c0_010 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 0 4).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨-1, 1, -1⟩ e1) ⟨0, 1, 0⟩ =
      ⟨0, 1, 1, 0⟩ := by
  rw [axes_0]
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, iTurn_iterate_zero, e1]

theorem quarter_coin_c0_010_quarter :
    Complex.normSq (cpart true (⟨0, 1, 1, 0⟩ : Num4)) = 1 ∧ Complex.normSq (cpart false (⟨0, 1, 1, 0⟩ : Num4)) = 1 ∧
      star (cpart true (⟨0, 1, 1, 0⟩ : Num4)) * cpart false (⟨0, 1, 1, 0⟩ : Num4) = -Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cpart, Complex.normSq_apply]
  · simp [cpart, Complex.normSq_apply]
  · apply Complex.ext <;> simp [cpart, Complex.mul_re, Complex.mul_im]

/-- From context 0, four ticks from the unit number with the axis at ⟨0, 1, -1⟩ leave at ⟨1, 1, 0⟩ the parts
-1 + (0)i and 1 + (0)i. -/
theorem quarter_coin_c0_110 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 0 4).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨0, 1, -1⟩ e1) ⟨1, 1, 0⟩ =
      ⟨-1, 0, 1, 0⟩ := by
  rw [axes_0]
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, w1, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

theorem quarter_coin_c0_110_quarter :
    Complex.normSq (cpart true (⟨-1, 0, 1, 0⟩ : Num4)) = 1 ∧ Complex.normSq (cpart false (⟨-1, 0, 1, 0⟩ : Num4)) = 1 ∧
      star (cpart true (⟨-1, 0, 1, 0⟩ : Num4)) * cpart false (⟨-1, 0, 1, 0⟩ : Num4) = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cpart, Complex.normSq_apply]
  · simp [cpart, Complex.normSq_apply]
  · apply Complex.ext <;> simp [cpart, Complex.mul_re, Complex.mul_im]

/-- From context 1, four ticks from the unit number with the axis at ⟨-1, -1, 0⟩ leave at ⟨0, 0, 0⟩ the parts
0 + (1)i and 1 + (0)i. -/
theorem quarter_coin_c1_000 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 1 4).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨-1, -1, 0⟩ e1) ⟨0, 0, 0⟩ =
      ⟨0, 1, 1, 0⟩ := by
  rw [axes_1]
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, iTurn_iterate_zero, e1]

theorem quarter_coin_c1_000_quarter :
    Complex.normSq (cpart true (⟨0, 1, 1, 0⟩ : Num4)) = 1 ∧ Complex.normSq (cpart false (⟨0, 1, 1, 0⟩ : Num4)) = 1 ∧
      star (cpart true (⟨0, 1, 1, 0⟩ : Num4)) * cpart false (⟨0, 1, 1, 0⟩ : Num4) = -Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cpart, Complex.normSq_apply]
  · simp [cpart, Complex.normSq_apply]
  · apply Complex.ext <;> simp [cpart, Complex.mul_re, Complex.mul_im]

/-- From context 1, four ticks from the unit number with the axis at ⟨0, -1, 0⟩ leave at ⟨1, 0, 0⟩ the parts
0 + (1)i and 1 + (0)i. -/
theorem quarter_coin_c1_100 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 1 4).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨0, -1, 0⟩ e1) ⟨1, 0, 0⟩ =
      ⟨0, 1, 1, 0⟩ := by
  rw [axes_1]
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, iTurn_iterate_zero, e1]

theorem quarter_coin_c1_100_quarter :
    Complex.normSq (cpart true (⟨0, 1, 1, 0⟩ : Num4)) = 1 ∧ Complex.normSq (cpart false (⟨0, 1, 1, 0⟩ : Num4)) = 1 ∧
      star (cpart true (⟨0, 1, 1, 0⟩ : Num4)) * cpart false (⟨0, 1, 1, 0⟩ : Num4) = -Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cpart, Complex.normSq_apply]
  · simp [cpart, Complex.normSq_apply]
  · apply Complex.ext <;> simp [cpart, Complex.mul_re, Complex.mul_im]

/-- From context 1, four ticks from the unit number with the axis at ⟨-1, 0, 0⟩ leave at ⟨0, 1, 0⟩ the parts
0 + (1)i and 1 + (0)i. -/
theorem quarter_coin_c1_010 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 1 4).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨-1, 0, 0⟩ e1) ⟨0, 1, 0⟩ =
      ⟨0, 1, 1, 0⟩ := by
  rw [axes_1]
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, iTurn_iterate_zero, e1]

theorem quarter_coin_c1_010_quarter :
    Complex.normSq (cpart true (⟨0, 1, 1, 0⟩ : Num4)) = 1 ∧ Complex.normSq (cpart false (⟨0, 1, 1, 0⟩ : Num4)) = 1 ∧
      star (cpart true (⟨0, 1, 1, 0⟩ : Num4)) * cpart false (⟨0, 1, 1, 0⟩ : Num4) = -Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cpart, Complex.normSq_apply]
  · simp [cpart, Complex.normSq_apply]
  · apply Complex.ext <;> simp [cpart, Complex.mul_re, Complex.mul_im]

/-- From context 1, four ticks from the unit number with the axis at ⟨0, 0, 0⟩ leave at ⟨1, 1, 0⟩ the parts
-1 + (0)i and 0 + (1)i. -/
theorem quarter_coin_c1_110 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 1 4).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨0, 0, 0⟩ e1) ⟨1, 1, 0⟩ =
      ⟨-1, 0, 0, 1⟩ := by
  rw [axes_1]
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, w1, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

theorem quarter_coin_c1_110_quarter :
    Complex.normSq (cpart true (⟨-1, 0, 0, 1⟩ : Num4)) = 1 ∧ Complex.normSq (cpart false (⟨-1, 0, 0, 1⟩ : Num4)) = 1 ∧
      star (cpart true (⟨-1, 0, 0, 1⟩ : Num4)) * cpart false (⟨-1, 0, 0, 1⟩ : Num4) = -Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cpart, Complex.normSq_apply]
  · simp [cpart, Complex.normSq_apply]
  · apply Complex.ext <;> simp [cpart, Complex.mul_re, Complex.mul_im]

/-- From context 2, four ticks from the unit number with the axis at ⟨0, -1, -1⟩ leave at ⟨0, 0, 0⟩ the parts
0 + (1)i and 1 + (0)i. -/
theorem quarter_coin_c2_000 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 2 4).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨0, -1, -1⟩ e1) ⟨0, 0, 0⟩ =
      ⟨0, 1, 1, 0⟩ := by
  rw [axes_2]
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, iTurn_iterate_zero, e1]

theorem quarter_coin_c2_000_quarter :
    Complex.normSq (cpart true (⟨0, 1, 1, 0⟩ : Num4)) = 1 ∧ Complex.normSq (cpart false (⟨0, 1, 1, 0⟩ : Num4)) = 1 ∧
      star (cpart true (⟨0, 1, 1, 0⟩ : Num4)) * cpart false (⟨0, 1, 1, 0⟩ : Num4) = -Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cpart, Complex.normSq_apply]
  · simp [cpart, Complex.normSq_apply]
  · apply Complex.ext <;> simp [cpart, Complex.mul_re, Complex.mul_im]

/-- From context 2, four ticks from the unit number with the axis at ⟨1, -1, -1⟩ leave at ⟨1, 0, 0⟩ the parts
0 + (1)i and 1 + (0)i. -/
theorem quarter_coin_c2_100 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 2 4).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨1, -1, -1⟩ e1) ⟨1, 0, 0⟩ =
      ⟨0, 1, 1, 0⟩ := by
  rw [axes_2]
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, iTurn_iterate_zero, e1]

theorem quarter_coin_c2_100_quarter :
    Complex.normSq (cpart true (⟨0, 1, 1, 0⟩ : Num4)) = 1 ∧ Complex.normSq (cpart false (⟨0, 1, 1, 0⟩ : Num4)) = 1 ∧
      star (cpart true (⟨0, 1, 1, 0⟩ : Num4)) * cpart false (⟨0, 1, 1, 0⟩ : Num4) = -Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cpart, Complex.normSq_apply]
  · simp [cpart, Complex.normSq_apply]
  · apply Complex.ext <;> simp [cpart, Complex.mul_re, Complex.mul_im]

/-- From context 2, four ticks from the unit number with the axis at ⟨0, 0, -1⟩ leave at ⟨0, 1, 0⟩ the parts
0 + (1)i and 0 + (1)i. -/
theorem quarter_coin_c2_010 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 2 4).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨0, 0, -1⟩ e1) ⟨0, 1, 0⟩ =
      ⟨0, 1, 0, 1⟩ := by
  rw [axes_2]
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, w1, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

theorem quarter_coin_c2_010_quarter :
    Complex.normSq (cpart true (⟨0, 1, 0, 1⟩ : Num4)) = 1 ∧ Complex.normSq (cpart false (⟨0, 1, 0, 1⟩ : Num4)) = 1 ∧
      star (cpart true (⟨0, 1, 0, 1⟩ : Num4)) * cpart false (⟨0, 1, 0, 1⟩ : Num4) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cpart, Complex.normSq_apply]
  · simp [cpart, Complex.normSq_apply]
  · apply Complex.ext <;> simp [cpart, Complex.mul_re, Complex.mul_im]

/-- From context 2, four ticks from the unit number with the axis at ⟨1, 0, -1⟩ leave at ⟨1, 1, 0⟩ the parts
0 + (1)i and 0 + (1)i. -/
theorem quarter_coin_c2_110 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 2 4).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨1, 0, -1⟩ e1) ⟨1, 1, 0⟩ =
      ⟨0, 1, 0, 1⟩ := by
  rw [axes_2]
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, w1, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

theorem quarter_coin_c2_110_quarter :
    Complex.normSq (cpart true (⟨0, 1, 0, 1⟩ : Num4)) = 1 ∧ Complex.normSq (cpart false (⟨0, 1, 0, 1⟩ : Num4)) = 1 ∧
      star (cpart true (⟨0, 1, 0, 1⟩ : Num4)) * cpart false (⟨0, 1, 0, 1⟩ : Num4) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cpart, Complex.normSq_apply]
  · simp [cpart, Complex.normSq_apply]
  · apply Complex.ext <;> simp [cpart, Complex.mul_re, Complex.mul_im]


/-! ## 5. The shape: each branch is a reading along Py(±v) with its post-vector -/

open APFSib.Steering in
theorem conj_normSq (z : ℂ) (h : Complex.normSq z = 1) : star z * z = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, h, Complex.ofReal_one]

open APFSib.Steering in
theorem form_top (F : M2) : form F ![1, 0] = F 0 0 := by
  simp [form, Fin.sum_univ_two]

open APFSib.Steering in
theorem form_bottom (F : M2) : form F ![0, 1] = F 1 1 := by
  simp [form, Fin.sum_univ_two]

open APFSib.Steering in
theorem real_of_PCf (F : M2) (hF : PCf F) (x : Fin 2 → ℂ) : form F x = (((form F x).re : ℝ) : ℂ) :=
  Complex.ext rfl (by rw [(hF x).1, Complex.ofReal_im])

open APFSib.Steering in
/-- A branch whose operator is c times the matrix with top row (a, b): every effect F is read through it as twice
|c|² times F's form on the top unit vector, times the reading Py(conj a · b). -/
theorem shape_top (c a b : ℂ) (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1) (F : M2) (hF : PCf F) :
    (c • !![a, b; 0, 0])ᴴ * F * (c • !![a, b; 0, 0]) =
      ((2 * Complex.normSq c * (form F ![1, 0]).re : ℝ) : ℂ) • Py (star a * b) := by
  have h0 := real_of_PCf F hF ![1, 0]
  rw [form_top] at h0
  have ea : (starRingEnd ℂ) a * a = 1 := by rw [← Complex.star_def]; exact conj_normSq a ha
  have eb : (starRingEnd ℂ) b * b = 1 := by rw [← Complex.star_def]; exact conj_normSq b hb
  have ec : (starRingEnd ℂ) c * c = (Complex.normSq c : ℂ) := by rw [Complex.normSq_eq_conj_mul_self]
  rw [form_top]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Py]
  · linear_combination ((starRingEnd ℂ) a * a * F 0 0) * ec + ((Complex.normSq c : ℂ) * F 0 0) * ea +
      (Complex.normSq c : ℂ) * h0
  · linear_combination ((starRingEnd ℂ) a * b * F 0 0) * ec + ((Complex.normSq c : ℂ) * (starRingEnd ℂ) a * b) * h0
  · linear_combination ((starRingEnd ℂ) b * a * F 0 0) * ec + ((Complex.normSq c : ℂ) * a * (starRingEnd ℂ) b) * h0
  · linear_combination ((starRingEnd ℂ) b * b * F 0 0) * ec + ((Complex.normSq c : ℂ) * F 0 0) * eb +
      (Complex.normSq c : ℂ) * h0


open APFSib.Steering in
/-- The same for the bottom row: the post-vector is the bottom unit vector. -/
theorem shape_bottom (c a b : ℂ) (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1) (F : M2) (hF : PCf F) :
    (c • !![0, 0; a, b])ᴴ * F * (c • !![0, 0; a, b]) =
      ((2 * Complex.normSq c * (form F ![0, 1]).re : ℝ) : ℂ) • Py (star a * b) := by
  have h0 := real_of_PCf F hF ![0, 1]
  rw [form_bottom] at h0
  have ea : (starRingEnd ℂ) a * a = 1 := by rw [← Complex.star_def]; exact conj_normSq a ha
  have eb : (starRingEnd ℂ) b * b = 1 := by rw [← Complex.star_def]; exact conj_normSq b hb
  have ec : (starRingEnd ℂ) c * c = (Complex.normSq c : ℂ) := by rw [Complex.normSq_eq_conj_mul_self]
  rw [form_bottom]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Py]
  · linear_combination ((starRingEnd ℂ) a * a * F 1 1) * ec + ((Complex.normSq c : ℂ) * F 1 1) * ea +
      (Complex.normSq c : ℂ) * h0
  · linear_combination ((starRingEnd ℂ) a * b * F 1 1) * ec + ((Complex.normSq c : ℂ) * (starRingEnd ℂ) a * b) * h0
  · linear_combination ((starRingEnd ℂ) b * a * F 1 1) * ec + ((Complex.normSq c : ℂ) * a * (starRingEnd ℂ) b) * h0
  · linear_combination ((starRingEnd ℂ) b * b * F 1 1) * ec + ((Complex.normSq c : ℂ) * F 1 1) * eb +
      (Complex.normSq c : ℂ) * h0

open APFSib.Steering in
theorem Py_add_neg (v : ℂ) : Py v + Py (-v) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Py] <;> ring

open APFSib.Steering in
theorem rowsq_top (a b : ℂ) (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1) :
    (!![a, b; 0, 0])ᴴ * !![a, b; 0, 0] = (2 : ℂ) • Py (star a * b) := by
  have ea : (starRingEnd ℂ) a * a = 1 := by rw [← Complex.star_def]; exact conj_normSq a ha
  have eb : (starRingEnd ℂ) b * b = 1 := by rw [← Complex.star_def]; exact conj_normSq b hb
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Py]
  · exact ea
  · ring
  · ring
  · exact eb

open APFSib.Steering in
theorem rowsq_bottom (a b : ℂ) (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1) :
    (!![0, 0; a, b])ᴴ * !![0, 0; a, b] = (2 : ℂ) • Py (star a * b) := by
  have ea : (starRingEnd ℂ) a * a = 1 := by rw [← Complex.star_def]; exact conj_normSq a ha
  have eb : (starRingEnd ℂ) b * b = 1 := by rw [← Complex.star_def]; exact conj_normSq b hb
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Py]
  · exact ea
  · ring
  · ring
  · exact eb

open APFSib.Steering in
/-- The eight rows of the x-reading's branches, for a partner with parts A and B of length one: top and bottom,
(A, -B) and (A, B) from the mark on the same side, (B, A) and (B, -A) from the mark on opposite sides. Their squares
sum to eight, so with every branch divided by the square root of eight the instrument's operators sum to one. -/
theorem the_eight_rows_sum_to_eight (A B : ℂ) (hA : Complex.normSq A = 1) (hB : Complex.normSq B = 1) :
    (!![A, -B; 0, 0])ᴴ * !![A, -B; 0, 0] + (!![A, B; 0, 0])ᴴ * !![A, B; 0, 0] +
      (!![0, 0; A, B])ᴴ * !![0, 0; A, B] + (!![0, 0; A, -B])ᴴ * !![0, 0; A, -B] +
      ((!![B, A; 0, 0])ᴴ * !![B, A; 0, 0] + (!![B, -A; 0, 0])ᴴ * !![B, -A; 0, 0] +
      (!![0, 0; B, -A])ᴴ * !![0, 0; B, -A] + (!![0, 0; B, A])ᴴ * !![0, 0; B, A]) = (8 : ℂ) • 1 := by
  have hnB : Complex.normSq (-B) = 1 := by rw [Complex.normSq_neg, hB]
  have hnA : Complex.normSq (-A) = 1 := by rw [Complex.normSq_neg, hA]
  rw [rowsq_top A (-B) hA hnB, rowsq_top A B hA hB, rowsq_bottom A B hA hB, rowsq_bottom A (-B) hA hnB,
    rowsq_top B A hB hA, rowsq_top B (-A) hB hnA, rowsq_bottom B (-A) hB hnA, rowsq_bottom B A hB hA]
  have e1 : star A * -B = -(star A * B) := by ring
  have e2 : star B * -A = -(star B * A) := by ring
  rw [e1, e2]
  have h1 := Py_add_neg (star A * B)
  have h2 := Py_add_neg (star B * A)
  calc (2 : ℂ) • Py (-(star A * B)) + (2 : ℂ) • Py (star A * B) + (2 : ℂ) • Py (star A * B) +
        (2 : ℂ) • Py (-(star A * B)) + ((2 : ℂ) • Py (star B * A) + (2 : ℂ) • Py (-(star B * A)) +
        (2 : ℂ) • Py (-(star B * A)) + (2 : ℂ) • Py (star B * A))
      = (4 : ℂ) • (Py (star A * B) + Py (-(star A * B))) + (4 : ℂ) • (Py (star B * A) + Py (-(star B * A))) := by
        simp only [smul_add]; module
    _ = (8 : ℂ) • 1 := by rw [h1, h2, ← add_smul]; norm_num

/-- For a quarter coin the reading from the mark on opposite sides is along the same axis: conj(A) B is real or
imaginary, so conj(B) A, its conjugate, is plus or minus it. -/
theorem quarter_conj (v : ℂ) (h : v = 1 ∨ v = -1 ∨ v = Complex.I ∨ v = -Complex.I) : star v = v ∨ star v = -v := by
  rcases h with rfl | rfl | rfl | rfl
  · left; simp
  · left; simp
  · right; simp [Complex.conj_I]
  · right; simp [Complex.conj_I]

open APFSib.Steering in
/-- So every branch of the x-reading with such a partner reads along Py(v) or Py(-v), for v = conj(A) B: rows
(A, -B), (A, B), (B, A), (B, -A), at the top or the bottom, each times any c. -/
theorem every_row_reads_along_one_axis (A B c : ℂ) (hA : Complex.normSq A = 1) (hB : Complex.normSq B = 1)
    (hv : star (star A * B) = star A * B ∨ star (star A * B) = -(star A * B)) (top : Bool) (first sgn : Bool)
    (F : M2) (hF : PCf F) :
    ∃ pos : Bool,
      (c • (if top then !![(if first then A else B), (if sgn then 1 else -1) * (if first then B else A); 0, 0]
        else !![0, 0; (if first then A else B), (if sgn then 1 else -1) * (if first then B else A)]))ᴴ * F *
      (c • (if top then !![(if first then A else B), (if sgn then 1 else -1) * (if first then B else A); 0, 0]
        else !![0, 0; (if first then A else B), (if sgn then 1 else -1) * (if first then B else A)])) =
      ((2 * Complex.normSq c * (form F (if top then ![1, 0] else ![0, 1])).re : ℝ) : ℂ) •
        Py (if pos then star A * B else -(star A * B)) := by
  have hb : ∀ (s : Bool) (z : ℂ), Complex.normSq z = 1 → Complex.normSq ((if s then 1 else -1) * z) = 1 := by
    intro s z hz; cases s <;> simp [hz]
  have key : ∀ (a b : ℂ), Complex.normSq a = 1 → Complex.normSq b = 1 →
      (c • (if top then !![a, b; 0, 0] else !![0, 0; a, b]))ᴴ * F * (c • (if top then !![a, b; 0, 0] else !![0, 0; a, b])) =
        ((2 * Complex.normSq c * (form F (if top then ![1, 0] else ![0, 1])).re : ℝ) : ℂ) • Py (star a * b) := by
    intro a b ha hb'
    cases top
    · exact shape_bottom c a b ha hb' F hF
    · exact shape_top c a b ha hb' F hF
  cases first
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [key B _ hB (hb sgn A hA)]
    have e : star B * ((if sgn then 1 else -1) * A) = (if sgn then 1 else -1) * star (star A * B) := by
      simp only [star_mul', star_star]; ring
    rw [e]
    rcases hv with hv | hv
    · rw [hv]; exact ⟨sgn, by cases sgn <;> simp⟩
    · rw [hv]; exact ⟨!sgn, by cases sgn <;> simp⟩
  · simp only [↓reduceIte]
    rw [key A _ hA (hb sgn B hB)]
    exact ⟨sgn, by cases sgn <;> simp⟩


/-! ## 6. Each branch's post-number is a phase times its row on the carrier's number -/

theorem post_same_AA (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v w : Num4) :
    ![cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (ahead k2 p)).1, cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (ahead k2 p)).2] =
      (Complex.I ^ (l2 p).val * Complex.I ^ (l1 p).val) • (!![cpart true w, -cpart false w; 0, 0] *ᵥ ![cpart true v, cpart false v]) := by
  obtain ⟨h1, h2, h3, h4⟩ := branch_same_AA k1 k2 l1 l2 p v w
  ext i
  fin_cases i <;> simp [h1, h2]
  ring

theorem post_same_AB (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v w : Num4) :
    ![cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (behind k2 p)).1, cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (behind k2 p)).2] =
      (Complex.I ^ (-(l2 (behind k2 p))).val * Complex.I ^ (l1 p).val) • (!![cpart true w, cpart false w; 0, 0] *ᵥ ![cpart true v, cpart false v]) := by
  obtain ⟨h1, h2, h3, h4⟩ := branch_same_AB k1 k2 l1 l2 p v w
  ext i
  fin_cases i <;> simp [h3, h4]
  ring

theorem post_same_BA (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v w : Num4) :
    ![cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (ahead k2 p)).1, cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (ahead k2 p)).2] =
      (Complex.I ^ (l2 p).val * Complex.I ^ (-(l1 (behind k1 p))).val) • (!![0, 0; cpart true w, cpart false w] *ᵥ ![cpart true v, cpart false v]) := by
  obtain ⟨h1, h2, h3, h4⟩ := branch_same_BA k1 k2 l1 l2 p v w
  ext i
  fin_cases i <;> simp [h1, h2]
  ring

theorem post_same_BB (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v w : Num4) :
    ![cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (behind k2 p)).1, cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p true (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (behind k2 p)).2] =
      (Complex.I ^ (-(l2 (behind k2 p))).val * Complex.I ^ (-(l1 (behind k1 p))).val) • (!![0, 0; cpart true w, -cpart false w] *ᵥ ![cpart true v, cpart false v]) := by
  obtain ⟨h1, h2, h3, h4⟩ := branch_same_BB k1 k2 l1 l2 p v w
  ext i
  fin_cases i <;> simp [h3, h4]
  ring

theorem post_opp_AA (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v w : Num4) :
    ![cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (ahead k2 p)).1, cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (ahead k2 p)).2] =
      (Complex.I ^ (l2 p).val * Complex.I ^ (l1 p).val * Complex.I) • (!![cpart false w, cpart true w; 0, 0] *ᵥ ![cpart true v, cpart false v]) := by
  obtain ⟨h1, h2, h3, h4⟩ := branch_opp_AA k1 k2 l1 l2 p v w
  ext i
  fin_cases i <;> simp [h1, h2]
  ring

theorem post_opp_AB (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v w : Num4) :
    ![cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (behind k2 p)).1, cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (ahead k1 p) (behind k2 p)).2] =
      (Complex.I ^ (-(l2 (behind k2 p))).val * Complex.I ^ (l1 p).val * -Complex.I) • (!![cpart false w, -cpart true w; 0, 0] *ᵥ ![cpart true v, cpart false v]) := by
  obtain ⟨h1, h2, h3, h4⟩ := branch_opp_AB k1 k2 l1 l2 p v w
  ext i
  fin_cases i <;> simp [h3, h4]
  ring

theorem post_opp_BA (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v w : Num4) :
    ![cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (ahead k2 p)).1, cpart true (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (ahead k2 p)).2] =
      (Complex.I ^ (l2 p).val * Complex.I ^ (-(l1 (behind k1 p))).val * Complex.I) • (!![0, 0; cpart false w, -cpart true w] *ᵥ ![cpart true v, cpart false v]) := by
  obtain ⟨h1, h2, h3, h4⟩ := branch_opp_BA k1 k2 l1 l2 p v w
  ext i
  fin_cases i <;> simp [h1, h2]
  ring

theorem post_opp_BB (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (v w : Num4) :
    ![cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (behind k2 p)).1, cpart false (tickSecondThrough k2 l2 (tickFirstThrough k1 l1 (APFPaper6.TwoWaysGrid.madePairF p false (APFPaper6.TwoWaysGrid.pairF (onlyAt p v) (onlyAt p w)))) (behind k1 p) (behind k2 p)).2] =
      (Complex.I ^ (-(l2 (behind k2 p))).val * Complex.I ^ (-(l1 (behind k1 p))).val * -Complex.I) • (!![0, 0; cpart false w, cpart true w] *ᵥ ![cpart true v, cpart false v]) := by
  obtain ⟨h1, h2, h3, h4⟩ := branch_opp_BB k1 k2 l1 l2 p v w
  ext i
  fin_cases i <;> simp [h3, h4]
  ring

end APFSib.XReading

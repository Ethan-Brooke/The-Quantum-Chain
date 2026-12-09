/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_the_three_routes_to_the_sign_give_one_table_on_a_heading_reading_a_way_through_its_two_outputs_as_signs_is_the_condition_itself_and_only_the_makings_derive_headings_apart
title: The three routes to the sign give one table on a heading; reading a way through its two outputs as signs is
 the condition itself; and only the makings derive headings apart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 19:34 Pacific: "Proceed", to this seat's next step
 of 18:48: to set the routes to the sign side by side and say what each needs and whether one set follows from
 another. A direction; not a ruling. Lead L1 of the builder's plan of 18:06. Used as lemmas: the builder's rows
 351, 369 and 385; this seat's row 382. Set beside them and not imported for its statements: the builder's row
 386 (pass 377), whose calls 11 to 13 are put to the author and NOT ruled. Rulings behind the routes, by the
 records on file: record 104 with record 109's calls 2 and 3; 20 November 13:10 HST; 19 November 05:56 HST and
 20 November 13:28 HST as row 351 types them.
status: PROVED. Statements 1, 2, 5 and 6 are of this seat's SUPPLIED unit ways and of any whole-number table on
 pairs of them. Statements 3 and 4 take the builder's row 351 with its named hypotheses L, R0, Q and Jm, as it
 takes them. Nothing is derived from the six inputs. No call is taken as ruled.
statement: in words.
 1. On one heading, a table on pairs of ways is, four times over, read through some table on the two outputs,
    each output as a sign, exactly when the reverse turns every reading over in both places.
 2. On one heading, a table that the common knock keeps, the same in either order, in which the reverse turns
    every reading over, is half its value at a way with itself times the overlap.
 3. Under row 351's hypotheses for side b, the pair term of two unit ways read by their numbers is twice k
    times their overlap where both are on the second heading, and nought otherwise. (Side a is row 382.)
 4. Every whole-number mix of the two sides' tables meets the builder's two premises in the forms of his rows
    369 and 385: the common knock keeps the score, and two quarter turns of a held way count as the way with
    its sign turned.
 5. Control. A mix with different numbers on the two headings meets both premises, is the same in either
    order and is nought across headings, and is no multiple of the overlap.
 6. Control. The table that multiplies the outputs' signs whatever the headings meets both premises' conditions
    and is the same in either order, and it counts two for like ways on different headings.
note: Statement 1 sets the builder's call 12, on one heading, beside the condition of his row 369. Statement 2
 sets this seat's rows 378 to 380 beside his row 386, statements 1 and 2. Statements 5 and 6 show two things
 that neither premise gives: one number for both headings, and nought across headings.
 ON FILE BEFORE THIS, found by the three looks: this seat's hinge of 2026-11-27 (K1's score carried over a
 way's number, statement 2: a score the same in either order that the common quarter turn keeps, nought between
 the two sides, with K1's score at the unit of each side, is that score times the weight), whose named
 conditions ApartAsK1 and UnitsAsK1 are those two things; and its score file of 2026-12-01, item 9, of which
 statement 2 here is the case the same in either order, said in the overlap's terms. The hinge's control
 gNoApart is of the kind of statement 6. Only the makings (row 382, statement 7, and statement 3 here) derive
 nought across headings; the hinge takes it as K1's. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_K3_where_a_count_reads_each_way_through_K1s_table_on_its_two_outputs_and_a_hold_keeps_that_table_with_signs_the_count_is_the_overlap_and_a_realized_tally_is_its_number
import Theorems.Thm_APFSib_what_a_making_of_a_side_leaves_from_two_things_held_together_is_what_it_leaves_from_each_and_a_pair_term_on_unit_ways_the_overlap_so_the_poles_as_ruled_give_both_pieces_in_form_B
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TheThreeRoutesToTheSign

open APFPaper10.HeldQuotients APFPaper5.K3 APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays

/-- 1. On one heading, a table is read through a table on the two outputs, each output as a sign, exactly when
the reverse turns every reading over in both places. -/
theorem on_one_heading_a_count_reads_each_way_through_a_table_on_its_two_outputs_as_signs_exactly_when_the_reverse_turns_every_reading_over_in_both_places (P : UWay → UWay → ℤ) (h : Bool) :
    (∀ w w' : UWay, w.1 = h → w'.1 = h → P (oppU w) w' = -P w w' ∧ P w (oppU w') = -P w w') ↔
      ∃ G : Bool → Bool → ℤ, ∀ w w' : UWay, w.1 = h → w'.1 = h →
        4 * P w w' =
          ∑ i : Bool, ∑ j : Bool, signZ (if i then w.2.1 else w.2.2) * G i j * signZ (if j then w'.2.1 else w'.2.2) := by
  constructor
  · intro hodd
    refine ⟨fun i j =>
      if i then (if j then P (h, false, false) (h, false, false) - P (h, false, false) (h, true, false)
                    - P (h, true, false) (h, false, false) + P (h, true, false) (h, true, false)
                 else P (h, false, false) (h, false, false) + P (h, false, false) (h, true, false)
                    - P (h, true, false) (h, false, false) - P (h, true, false) (h, true, false))
      else (if j then P (h, false, false) (h, false, false) - P (h, false, false) (h, true, false)
                    + P (h, true, false) (h, false, false) - P (h, true, false) (h, true, false)
                 else P (h, false, false) (h, false, false) + P (h, false, false) (h, true, false)
                    + P (h, true, false) (h, false, false) + P (h, true, false) (h, true, false)), ?_⟩
    have L : ∀ (b c : Bool) (x : UWay), x.1 = h → P (h, !b, !c) x = -P (h, b, c) x := fun b c x hx =>
      (hodd (h, b, c) x rfl hx).1
    have R : ∀ (x : UWay) (b c : Bool), x.1 = h → P x (h, !b, !c) = -P x (h, b, c) := fun x b c hx =>
      (hodd x (h, b, c) hx rfl).2
    have l1 := fun x hx => L false false x hx
    have l2 := fun x hx => L true false x hx
    have r1 := fun x hx => R x false false hx
    have r2 := fun x hx => R x true false hx
    simp only [Bool.not_false, Bool.not_true] at l1 l2 r1 r2
    have a1 := l1 (h, false, false) rfl
    have a2 := l1 (h, true, false) rfl
    have a3 := l1 (h, true, true) rfl
    have a4 := l1 (h, false, true) rfl
    have b1 := l2 (h, false, false) rfl
    have b2 := l2 (h, true, false) rfl
    have b3 := l2 (h, true, true) rfl
    have b4 := l2 (h, false, true) rfl
    have c1 := r1 (h, false, false) rfl
    have c2 := r1 (h, true, false) rfl
    have d1 := r2 (h, false, false) rfl
    have d2 := r2 (h, true, false) rfl
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ hw hw'
    simp only at hw hw'
    subst hw
    subst hw'
    cases b <;> cases c <;> cases b' <;> cases c' <;>
      simp only [Fintype.sum_bool, signZ, if_true, Bool.false_eq_true, if_false] <;> linarith
  · rintro ⟨G, hG⟩ w w' hw hw'
    have o1 : (oppU w).1 = h := by rw [← hw]; rfl
    have o2 : (oppU w').1 = h := by rw [← hw']; rfl
    have e0 := hG w w' hw hw'
    have e1 := hG (oppU w) w' o1 hw'
    have e2 := hG w (oppU w') hw o2
    obtain ⟨a, b, c⟩ := w
    obtain ⟨a', b', c'⟩ := w'
    simp only [oppU, Fintype.sum_bool, signZ, if_true, Bool.false_eq_true, if_false] at e0 e1 e2
    constructor
    · cases b <;> cases c <;> cases b' <;> cases c' <;> simp only [oppU, Bool.not_false, Bool.not_true] at * <;>
        simp at e0 e1 e2 <;> linarith
    · cases b <;> cases c <;> cases b' <;> cases c' <;> simp only [oppU, Bool.not_false, Bool.not_true] at * <;>
        simp at e0 e1 e2 <;> linarith

/-- 2. On one heading, a table the common knock keeps, the same in either order, with the reverse turning every
reading over, is half its value at a way with itself times the overlap. -/
theorem on_one_heading_a_table_the_common_knock_keeps_the_same_in_either_order_with_the_reverse_turning_it_over_is_half_its_own_value_times_the_overlap
    (P : UWay → UWay → ℤ) (h : Bool)
    (hk : ∀ w w', P (knockU w) (knockU w') = P w w')
    (hsym : ∀ w w', P w w' = P w' w)
    (hr : ∀ w w' : UWay, w.1 = h → w'.1 = h → P (oppU w) w' = -P w w') :
    ∀ w w' : UWay, w.1 = h → w'.1 = h →
      2 * P w w' = P (h, false, false) (h, false, false) * overlapU w w' := by
  have kk : ∀ w : UWay, knockU (knockU w) = oppU w := by decide
  have k4 : ∀ w : UWay, knockU (knockU (knockU (knockU w))) = w := by decide
  have k1 : ∀ w : UWay, (knockU w).1 = w.1 := by decide
  have cyc : ∀ v v' : UWay, v.1 = v'.1 →
      v' = v ∨ v' = knockU v ∨ v' = knockU (knockU v) ∨ v' = knockU (knockU (knockU v)) := by decide
  have ov0 : ∀ w : UWay, overlapU w w = 2 := by decide
  have ov1 : ∀ w : UWay, overlapU w (knockU w) = 0 := by decide
  have ov2 : ∀ w : UWay, overlapU w (knockU (knockU w)) = -2 := by decide
  have ov3 : ∀ w : UWay, overlapU w (knockU (knockU (knockU w))) = 0 := by decide
  -- ways a knock apart count nothing together
  have hq : ∀ w : UWay, w.1 = h → P (knockU w) w = 0 := by
    intro w hw
    have e1 := hk w (knockU w)
    rw [kk] at e1
    have e2 := hr w (knockU w) hw (by rw [k1]; exact hw)
    have e3 := hsym w (knockU w)
    have e4 := hsym (knockU w) (oppU w)
    linarith
  -- a way with itself counts the same all along the heading
  have hd : ∀ w : UWay, w.1 = h → P w w = P (h, false, false) (h, false, false) := by
    intro w hw
    have h1 := hk (h, false, false) (h, false, false)
    have h2 := hk (knockU (h, false, false)) (knockU (h, false, false))
    have h3 := hk (knockU (knockU (h, false, false))) (knockU (knockU (h, false, false)))
    rcases cyc (h, false, false) w hw.symm with e | e | e | e
    · rw [e]
    · rw [e]; exact h1
    · rw [e]; linarith
    · rw [e]; linarith
  intro w w' hw hw'
  have hw1 : (knockU w).1 = h := by rw [k1]; exact hw
  have hw2 : (knockU (knockU w)).1 = h := by rw [k1]; exact hw1
  rcases cyc w w' (by rw [hw, hw']) with e | e | e | e
  · rw [e, ov0, hd w hw]; ring
  · rw [e, ov1, hsym, hq w hw]; ring
  · rw [e, ov2, kk, hsym, hr w w hw hw, hd w hw]; ring
  · rw [e, ov3]
    have e1 := hk w (knockU (knockU (knockU w)))
    rw [k4] at e1
    rw [← e1, hq w hw]; ring

/-- 3. For side b: the pair term of two unit ways read by their numbers. -/
theorem for_two_unit_ways_the_pair_term_at_a_making_of_side_b_is_twice_k_times_their_overlap_on_the_second_heading
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (M : Held2 × F → Held2 × F) (run : Held2 × F → Prop)
    (hadd : ∀ (h h' : Held2) (f f' : F),
      M (add2 h h', f + f') = (add2 (M (h, f)).1 (M (h', f')).1, (M (h, f)).2 + (M (h', f')).2))
    (hsmul : ∀ (r : ℝ) (h : Held2) (f : F), M (smul2 r h, r • f) = (smul2 r (M (h, f)).1, r • (M (h, f)).2))
    (hrun : ∀ x : Held2 × F, run x ↔ M x ≠ ((⟨0, 0, 0, 0⟩ : Held2), (0 : F)))
    (hu : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → run (⟨0, 0, x, y⟩, 0))
    (hv : ∀ (x y : ℝ) (f : F), (x ≠ 0 ∨ y ≠ 0) → ¬ run (⟨x, y, 0, 0⟩, f))
    (hJ : (M (⟨0, 0, 0, 1⟩, 0)).1 = commonTurn 0 1 (M (⟨0, 0, 1, 0⟩, 0)).1)
    (hA : (M (⟨0, 0, 1, 0⟩, 0)).1.a1 = 0 ∧ (M (⟨0, 0, 1, 0⟩, 0)).1.a2 = 0) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ (w w' : UWay) (f f' : F),
      recB (M (add2 ⟨((numU w).r : ℝ), ((numU w).x : ℝ), ((numU w).y : ℝ), ((numU w).z : ℝ)⟩
          ⟨((numU w').r : ℝ), ((numU w').x : ℝ), ((numU w').y : ℝ), ((numU w').z : ℝ)⟩, f + f')).1 =
        recB (M (⟨((numU w).r : ℝ), ((numU w).x : ℝ), ((numU w).y : ℝ), ((numU w).z : ℝ)⟩, f)).1 +
        recB (M (⟨((numU w').r : ℝ), ((numU w').x : ℝ), ((numU w').y : ℝ), ((numU w').z : ℝ)⟩, f')).1 +
        2 * k * (((if w.1 = false ∧ w'.1 = false then overlapU w w' else 0 : ℤ)) : ℝ) := by
  have hsplit := (APFPaper10.ThePolesAsRuled.side_b_can_be_gained_exactly_where_the_second_count_is_not_nought
    M run hadd hrun hu hv).1
  obtain ⟨k, hk0, hk⟩ :=
    APFPaper10.ThePolesAsRuled.the_count_a_making_of_side_b_leaves_is_one_number_times_the_second_count
      M hadd hsmul hsplit hJ hA
  refine ⟨k, hk0, ?_⟩
  intro w w' f f'
  rw [(hk _ (f + f')).1, (hk _ f).1, (hk _ f').1]
  have e : (numU w).y * (numU w').y + (numU w).z * (numU w').z =
      if w.1 = false ∧ w'.1 = false then overlapU w w' else 0 := by
    obtain ⟨a, b, c⟩ := w
    obtain ⟨a', b', c'⟩ := w'
    cases a <;> cases a' <;> simp [numU, overlapU]
  have e' : ((numU w).y : ℝ) * ((numU w').y : ℝ) + ((numU w).z : ℝ) * ((numU w').z : ℝ) =
      (((if w.1 = false ∧ w'.1 = false then overlapU w w' else 0 : ℤ)) : ℝ) := by
    exact_mod_cast e
  rw [← e']
  simp only [recB, add2]
  ring

/-- 4. Every whole-number mix of the two sides' tables meets the builder's two premises, in their own forms. -/
theorem every_whole_mix_of_the_two_sides_tables_meets_the_two_premises_the_common_knock_keeps_the_score_and_two_quarter_turns_count_as_the_sign_turned
    (ka kb : ℤ) :
    (∀ n m : Tally,
      ∑ v, ∑ v', knockT n v * (if v.1 = v'.1 then (if v.1 then ka else kb) * overlapU v v' else 0) * knockT m v' =
        ∑ v, ∑ v', n v * (if v.1 = v'.1 then (if v.1 then ka else kb) * overlapU v v' else 0) * m v') ∧
    (∀ (w : UWay) (m : Tally),
      ∑ v, ∑ v', single (knockU (knockU w)) v *
          (if v.1 = v'.1 then (if v.1 then ka else kb) * overlapU v v' else 0) * m v' =
        ∑ v, ∑ v', (fun u => -single w u) v *
          (if v.1 = v'.1 then (if v.1 then ka else kb) * overlapU v v' else 0) * m v') := by
  have k1 : ∀ w : UWay, (knockU w).1 = w.1 := by decide
  have o1 : ∀ w : UWay, (oppU w).1 = w.1 := by decide
  have hk0 : ∀ w w' : UWay, overlapU (knockU w) (knockU w') = overlapU w w' := by decide
  have hr0 : ∀ w v : UWay, overlapU (oppU w) v = -overlapU w v := by decide
  have hk : ∀ w w' : UWay,
      (fun v v' : UWay => if v.1 = v'.1 then (if v.1 then ka else kb) * overlapU v v' else 0) (knockU w) (knockU w') =
        (fun v v' : UWay => if v.1 = v'.1 then (if v.1 then ka else kb) * overlapU v v' else 0) w w' := by
    intro w w'
    simp only [k1, hk0]
  have hr : ∀ w v : UWay,
      (fun v v' : UWay => if v.1 = v'.1 then (if v.1 then ka else kb) * overlapU v v' else 0) (oppU w) v =
        -(fun v v' : UWay => if v.1 = v'.1 then (if v.1 then ka else kb) * overlapU v v' else 0) w v := by
    intro w v
    simp only [o1, hr0]
    split_ifs <;> ring
  exact ⟨APFPaper5.K3.TheKnockKeepsTheScore.where_the_knock_keeps_the_table_it_keeps_the_score _ hk,
    (APFPaper5.K3.HalfTurnIsSignTurned.record_104_at_the_half_turn_holds_exactly_when_the_reverse_turns_every_reading_over _).2 hr⟩

/-- 5. Control: different numbers on the two headings. -/
theorem control_a_mix_with_different_numbers_on_the_two_headings_is_the_same_in_either_order_and_nought_across_headings_and_is_no_multiple_of_the_overlap :
    (∀ w w' : UWay, (if w.1 = w'.1 then (if w.1 then (1 : ℤ) else 2) * overlapU w w' else 0) =
        (if w'.1 = w.1 then (if w'.1 then (1 : ℤ) else 2) * overlapU w' w else 0)) ∧
    (∀ w w' : UWay, w.1 ≠ w'.1 → (if w.1 = w'.1 then (if w.1 then (1 : ℤ) else 2) * overlapU w w' else 0) = 0) ∧
    ∀ c : ℤ, ∃ w w' : UWay,
      (if w.1 = w'.1 then (if w.1 then (1 : ℤ) else 2) * overlapU w w' else 0) ≠ c * overlapU w w' := by
  refine ⟨by decide, by decide, ?_⟩
  intro c
  by_cases hc : c = 1
  · refine ⟨(false, false, false), (false, false, false), ?_⟩
    subst hc
    decide
  · refine ⟨(true, false, false), (true, false, false), ?_⟩
    have e : overlapU (true, false, false) (true, false, false) = 2 := by decide
    simp only [if_true, e]
    omega

/-- 6. Control: the table that multiplies the outputs' signs whatever the headings. -/
theorem control_the_table_of_the_outputs_signs_whatever_the_headings_is_kept_by_the_knock_and_turned_over_by_the_reverse_and_counts_two_across_headings :
    (∀ w w' : UWay,
      signZ (knockU w).2.1 * signZ (knockU w').2.1 + signZ (knockU w).2.2 * signZ (knockU w').2.2 =
        signZ w.2.1 * signZ w'.2.1 + signZ w.2.2 * signZ w'.2.2) ∧
    (∀ w v : UWay,
      signZ (oppU w).2.1 * signZ v.2.1 + signZ (oppU w).2.2 * signZ v.2.2 =
        -(signZ w.2.1 * signZ v.2.1 + signZ w.2.2 * signZ v.2.2)) ∧
    (∀ w w' : UWay,
      signZ w.2.1 * signZ w'.2.1 + signZ w.2.2 * signZ w'.2.2 =
        signZ w'.2.1 * signZ w.2.1 + signZ w'.2.2 * signZ w.2.2) ∧
    signZ (true, false, false).2.1 * signZ (false, false, false).2.1 +
      signZ (true, false, false).2.2 * signZ (false, false, false).2.2 = 2 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end APFSib.TheThreeRoutesToTheSign

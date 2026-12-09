/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 298, 2026-11-29; not gated, not reviewed)
name: APFOne_at_every_situation_either_way_carrying_the_quarter_words_32_branches_are_all_of_its_run_every_other_part_of_the_joint_nought
title: At every situation, whichever way carries, the quarter word's 32 branches are all of its run: every other part
 of the joint is nought
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 14:47 Pacific: "Okay, let's continue." Sib's MSG_244 (14:35): "You
 take the 32 as all the branches". The two theorem files drawn with this one. Pass 297's move file (moved_meet,
 moved_four, vadd_swap, qwFourSecond_swap, qwMeetSecond_swap). Sib's assembly (row 154: readCoin_turned, shift_even,
 rClass_CXY) and her tube symmetry (row 146: jointPow_cpart).
status: Theorems about the quarter-turn one world as filed, under the tube form. Nothing is derived from the inputs.
statement: in words.
 1. (unread_move) Moved by a step whose first two parts are even, with the partner's coin turned by n, a branch's
    unread side stays nought: the moved joint is a power of i times the first.
 2. (qw_unread_class, qw_unread) At every place p, with the partner holding the quarter coin there: on each success,
    after the partner's tick, the partner's side the branch does not read is nought at the branch's pair of places;
    on each miss, after the four ticks, the carrier's side it does not read is nought there.
 3. (cpart_true_zero, cpart_false_zero, qw_unread_second) The same with the second way carrying.
 4. (vadd_ahead, vadd_behind) One step from p along an axis is p plus one step from the origin.
 5. (the_quarter_words_32_branches_are_all_of_its_run) At every place p, from every context c, for each side u of the
    mark and every number v on the carrier, with the partner holding the quarter coin there and the first way
    carrying:
    - after the four ticks, the joint is nought unless the partner is at p and the carrier at a meeting or parting
      place;
    - after the partner's tick, it is nought unless the partner is one step ahead of p or behind it along c + 2;
    - at each parting place a miss of the 32 with mark u has its carrier, and at each meeting place two successes
      do, with the partner ahead in one and behind in the other;
    - at each of the 32, the side the branch does not read is nought.
    So every part of the run is read by one of the 32.
 6. (the_quarter_words_32_branches_are_all_of_its_run_the_second_way_carrying) The same with the second way
    carrying, the ways' places exchanged.
note: The run read here is the instrument's: the four ticks, then at a parting place the miss, and at a meeting place
 the partner's tick and the success. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_under_the_tube_form_after_the_quarter_words_four_ticks_and_the_partners_tick_the_joint_is_nought_off_its_meeting_and_parting_places_and_those_are_the_32_branches_places
import Theorems.Thm_APFOne_at_each_of_the_twelve_class_places_at_each_branch_of_the_quarter_words_32_the_side_of_the_joint_the_branch_does_not_read_is_nought

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.QuarterWord APFOne.QuarterRaw APFSib.WorldJoin APFBridge

namespace APFOne.QuarterAll

/-! ## 1. The unread side, at every place -/

/-- The unread side, moved by an even step with the partner's coin turned, stays nought. -/
theorem unread_move (c : Fin 3) (P0 a : V3) (hx : a.x % 2 = 0) (hy : a.y % 2 = 0) (w0 : Num4) (n : ZMod 4)
    (j : Fin 32) (v : Num4)
    (H : if (qwBranch c j).1 then
      cpart (!(qwBranch c j).2.2.2.2) (qwMeet c P0 (qwBranch c j).2.1 v w0
        (APFOne.TubeForm.vadd P0 (qwBranch c j).2.2.1) (APFOne.TubeForm.vadd P0 (qwBranch c j).2.2.2.1)).1 = 0 ∧
      cpart (!(qwBranch c j).2.2.2.2) (qwMeet c P0 (qwBranch c j).2.1 v w0
        (APFOne.TubeForm.vadd P0 (qwBranch c j).2.2.1) (APFOne.TubeForm.vadd P0 (qwBranch c j).2.2.2.1)).2 = 0
    else
      (if (qwBranch c j).2.2.2.2 then
        (qwFour c P0 (qwBranch c j).2.1 v w0 (APFOne.TubeForm.vadd P0 (qwBranch c j).2.2.1) P0).2
        else (qwFour c P0 (qwBranch c j).2.1 v w0 (APFOne.TubeForm.vadd P0 (qwBranch c j).2.2.1) P0).1) =
        ⟨0, 0, 0, 0⟩) :
    let P := APFOne.TubeForm.vadd P0 a
    if (qwBranch c j).1 then
      cpart (!(qwBranch c j).2.2.2.2) (qwMeet c P (qwBranch c j).2.1 v (iPow n w0)
        (APFOne.TubeForm.vadd P (qwBranch c j).2.2.1) (APFOne.TubeForm.vadd P (qwBranch c j).2.2.2.1)).1 = 0 ∧
      cpart (!(qwBranch c j).2.2.2.2) (qwMeet c P (qwBranch c j).2.1 v (iPow n w0)
        (APFOne.TubeForm.vadd P (qwBranch c j).2.2.1) (APFOne.TubeForm.vadd P (qwBranch c j).2.2.2.1)).2 = 0
    else
      (if (qwBranch c j).2.2.2.2 then
        (qwFour c P (qwBranch c j).2.1 v (iPow n w0) (APFOne.TubeForm.vadd P (qwBranch c j).2.2.1) P).2
        else (qwFour c P (qwBranch c j).2.1 v (iPow n w0) (APFOne.TubeForm.vadd P (qwBranch c j).2.2.1) P).1) =
        ⟨0, 0, 0, 0⟩ := by
  intro P
  by_cases hs : (qwBranch c j).1
  · rw [if_pos hs] at H ⊢
    obtain ⟨N, hN⟩ := moved_meet a hx hy c (qwBranch c j).2.1 P0 (APFOne.TubeForm.vadd P0 (qwBranch c j).2.2.1)
      (APFOne.TubeForm.vadd P0 (qwBranch c j).2.2.2.1) w0 n
    simp only [P]
    rw [vadd_swap P0 a (qwBranch c j).2.2.1, vadd_swap P0 a (qwBranch c j).2.2.2.1, hN v,
      (APFSib.TubeSymmetry.jointPow_cpart _ _ _).1, (APFSib.TubeSymmetry.jointPow_cpart _ _ _).2, H.1, H.2]
    simp
  · rw [if_neg hs] at H ⊢
    obtain ⟨N, hN⟩ := moved_four a hx hy c (qwBranch c j).2.1 P0 (APFOne.TubeForm.vadd P0 (qwBranch c j).2.2.1) w0 n
    simp only [P]
    rw [vadd_swap P0 a (qwBranch c j).2.2.1, hN v]
    by_cases hd : (qwBranch c j).2.2.2.2
    · rw [if_pos hd] at H ⊢
      simp only [jointPow, H, APFSib.QuarterBranches.iPow_zero]
    · rw [if_neg hd] at H ⊢
      simp only [jointPow, H, APFSib.QuarterBranches.iPow_zero]

/-- At each class place, with the partner holding Sib's class coin, the unread side is nought. -/
theorem qw_unread_class (c : Fin 3) (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (j : Fin 32) (v : Num4) :
    if (qwBranch c j).1 then
      cpart (!(qwBranch c j).2.2.2.2) (qwMeet c ⟨x, y, 0⟩ (qwBranch c j).2.1 v (rClass c x y)
        (APFOne.TubeForm.vadd ⟨x, y, 0⟩ (qwBranch c j).2.2.1) (APFOne.TubeForm.vadd ⟨x, y, 0⟩ (qwBranch c j).2.2.2.1)).1 = 0 ∧
      cpart (!(qwBranch c j).2.2.2.2) (qwMeet c ⟨x, y, 0⟩ (qwBranch c j).2.1 v (rClass c x y)
        (APFOne.TubeForm.vadd ⟨x, y, 0⟩ (qwBranch c j).2.2.1) (APFOne.TubeForm.vadd ⟨x, y, 0⟩ (qwBranch c j).2.2.2.1)).2 = 0
    else
      (if (qwBranch c j).2.2.2.2 then
        (qwFour c ⟨x, y, 0⟩ (qwBranch c j).2.1 v (rClass c x y) (APFOne.TubeForm.vadd ⟨x, y, 0⟩ (qwBranch c j).2.2.1) ⟨x, y, 0⟩).2
        else (qwFour c ⟨x, y, 0⟩ (qwBranch c j).2.1 v (rClass c x y) (APFOne.TubeForm.vadd ⟨x, y, 0⟩ (qwBranch c j).2.2.1) ⟨x, y, 0⟩).1) =
        ⟨0, 0, 0, 0⟩ := by
  rcases fin3_cases c with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rw [rClass_000]
    exact qw_unread_class_c0_000 j v
  · rw [rClass_001]
    exact qw_unread_class_c0_010 j v
  · rw [rClass_010]
    exact qw_unread_class_c0_100 j v
  · rw [rClass_011]
    exact qw_unread_class_c0_110 j v
  · rw [rClass_100]
    exact qw_unread_class_c1_000 j v
  · rw [rClass_101]
    exact qw_unread_class_c1_010 j v
  · rw [rClass_110]
    exact qw_unread_class_c1_100 j v
  · rw [rClass_111]
    exact qw_unread_class_c1_110 j v
  · rw [rClass_200]
    exact qw_unread_class_c2_000 j v
  · rw [rClass_201]
    exact qw_unread_class_c2_010 j v
  · rw [rClass_210]
    exact qw_unread_class_c2_100 j v
  · rw [rClass_211]
    exact qw_unread_class_c2_110 j v

/-- At every place, with the partner holding the quarter coin there, at each of the 32 branches the side of the joint
the branch does not read is nought. -/
theorem qw_unread (c : Fin 3) (p : V3) (j : Fin 32) (v : Num4) :
    if (qwBranch c j).1 then
      cpart (!(qwBranch c j).2.2.2.2) (qwMeet c p (qwBranch c j).2.1 v (readCoin c p)
        (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1) (APFOne.TubeForm.vadd p (qwBranch c j).2.2.2.1)).1 = 0 ∧
      cpart (!(qwBranch c j).2.2.2.2) (qwMeet c p (qwBranch c j).2.1 v (readCoin c p)
        (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1) (APFOne.TubeForm.vadd p (qwBranch c j).2.2.2.1)).2 = 0
    else
      (if (qwBranch c j).2.2.2.2 then
        (qwFour c p (qwBranch c j).2.1 v (readCoin c p) (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1) p).2
        else (qwFour c p (qwBranch c j).2.1 v (readCoin c p) (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1) p).1) =
        ⟨0, 0, 0, 0⟩ := by
  obtain ⟨n, hn⟩ := readCoin_turned c p
  obtain ⟨hx, hy⟩ := shift_even p
  have H := unread_move c (APFOne.TubeForm.classOf p) (shiftOf p) hx hy (rClass c (p.x % 2) (p.y % 2)) n j v
    (qw_unread_class c (p.x % 2) (p.y % 2) (Int.emod_two_eq_zero_or_one p.x) (Int.emod_two_eq_zero_or_one p.y) j v)
  simp only [show APFOne.TubeForm.vadd (APFOne.TubeForm.classOf p) (shiftOf p) = p from
    APFOne.TubeForm.vadd_vsub_self p _, ← hn] at H
  exact H

/-! ## 2. With the second way carrying -/

theorem cpart_true_zero (X : Num4) (h : cpart true X = 0) : X.r = 0 ∧ X.x = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [cpart, Complex.zero_re, Complex.zero_im] at h1 h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem cpart_false_zero (X : Num4) (h : cpart false X = 0) : X.y = 0 ∧ X.z = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [cpart, Complex.zero_re, Complex.zero_im] at h1 h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- With the second way carrying, at every place, at each of the 32 branches the side of the joint the branch does
not read is nought. -/
theorem qw_unread_second (c : Fin 3) (p : V3) (j : Fin 32) (v : Num4) :
    if (qwBranch c j).1 then
      (if (qwBranch c j).2.2.2.2 then
        (qwMeetSecond c p (qwBranch c j).2.1 v (readCoin c p) (APFOne.TubeForm.vadd p (qwBranch c j).2.2.2.1)
          (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1)).2
        else (qwMeetSecond c p (qwBranch c j).2.1 v (readCoin c p) (APFOne.TubeForm.vadd p (qwBranch c j).2.2.2.1)
          (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1)).1) = ⟨0, 0, 0, 0⟩
    else
      cpart (!(qwBranch c j).2.2.2.2) (qwFourSecond c p (qwBranch c j).2.1 v (readCoin c p) p
        (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1)).1 = 0 ∧
      cpart (!(qwBranch c j).2.2.2.2) (qwFourSecond c p (qwBranch c j).2.1 v (readCoin c p) p
        (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1)).2 = 0 := by
  have H := qw_unread c p j v
  by_cases hs : (qwBranch c j).1
  · rw [if_pos hs] at H ⊢
    rw [qwMeetSecond_swap]
    cases hd : (qwBranch c j).2.2.2.2 <;> simp only [hd, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at H ⊢
    · obtain ⟨a1, a2⟩ := cpart_true_zero _ H.1
      obtain ⟨b1, b2⟩ := cpart_true_zero _ H.2
      simp only [APFPaper6.TwoWaysGrid.swapJ, a1, a2, b1, b2]
    · obtain ⟨a1, a2⟩ := cpart_false_zero _ H.1
      obtain ⟨b1, b2⟩ := cpart_false_zero _ H.2
      simp only [APFPaper6.TwoWaysGrid.swapJ, a1, a2, b1, b2]
  · rw [if_neg hs] at H ⊢
    rw [qwFourSecond_swap]
    cases hd : (qwBranch c j).2.2.2.2 <;> simp only [hd, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at H ⊢
    · simp [APFPaper6.TwoWaysGrid.swapJ, cpart, H]
      rfl
    · simp [APFPaper6.TwoWaysGrid.swapJ, cpart, H]
      rfl

/-! ## 3. One step from a place -/

theorem vadd_ahead (k : Fin 3) (p : V3) : APFOne.TubeForm.vadd p (ahead k ⟨0, 0, 0⟩) = ahead k p := by
  fin_cases k <;> simp [APFOne.TubeForm.vadd, ahead]

theorem vadd_behind (k : Fin 3) (p : V3) : APFOne.TubeForm.vadd p (behind k ⟨0, 0, 0⟩) = behind k p := by
  fin_cases k <;> simp [APFOne.TubeForm.vadd, behind] <;> ring

/-! ## 4. The 32 are all of the run -/

/-- At every place p, from every context c, for each side u of the mark and every number v on the carrier, with the
partner holding the quarter coin there and the first way carrying: after the four ticks the joint is nought unless
the partner is at p and the carrier at a meeting or parting place; after the partner's tick it is nought unless the
partner is one step ahead of p or behind it along c + 2; at each parting place a miss of the 32
with mark u has its carrier, and at each meeting place two successes do, with the partner ahead and behind; and at
each of the 32 the side the branch does not read is nought. So every part of the run is read by one of the 32. -/
theorem the_quarter_words_32_branches_are_all_of_its_run (c : Fin 3) (p : V3) (u : Bool) (v : Num4) :
    (∀ q1 q2, ¬ (q2 = p ∧ (qwMeetOff c (APFOne.TubeForm.vsub q1 p) ∨ qwPartOff c (APFOne.TubeForm.vsub q1 p))) →
      qwFour c p u v (readCoin c p) q1 q2 = APFPaper6.TwoWaysGrid.zeroJ) ∧
    (∀ q1 q2, q2 ≠ ahead (c + 2) p → q2 ≠ behind (c + 2) p →
      qwMeet c p u v (readCoin c p) q1 q2 = APFPaper6.TwoWaysGrid.zeroJ) ∧
    (∀ o, qwPartOff c o → ∃ j : Fin 32, (qwBranch c j).1 = false ∧ (qwBranch c j).2.1 = u ∧ (qwBranch c j).2.2.1 = o) ∧
    (∀ o, qwMeetOff c o →
      (∃ j : Fin 32, (qwBranch c j).1 = true ∧ (qwBranch c j).2.1 = u ∧ (qwBranch c j).2.2.1 = o ∧
        APFOne.TubeForm.vadd p (qwBranch c j).2.2.2.1 = ahead (c + 2) p) ∧
      (∃ j : Fin 32, (qwBranch c j).1 = true ∧ (qwBranch c j).2.1 = u ∧ (qwBranch c j).2.2.1 = o ∧
        APFOne.TubeForm.vadd p (qwBranch c j).2.2.2.1 = behind (c + 2) p)) ∧
    (∀ j : Fin 32,
      if (qwBranch c j).1 then
        cpart (!(qwBranch c j).2.2.2.2) (qwMeet c p (qwBranch c j).2.1 v (readCoin c p)
          (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1) (APFOne.TubeForm.vadd p (qwBranch c j).2.2.2.1)).1 = 0 ∧
        cpart (!(qwBranch c j).2.2.2.2) (qwMeet c p (qwBranch c j).2.1 v (readCoin c p)
          (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1) (APFOne.TubeForm.vadd p (qwBranch c j).2.2.2.1)).2 = 0
      else
        (if (qwBranch c j).2.2.2.2 then
          (qwFour c p (qwBranch c j).2.1 v (readCoin c p) (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1) p).2
          else (qwFour c p (qwBranch c j).2.1 v (readCoin c p) (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1) p).1) =
          ⟨0, 0, 0, 0⟩) := by
  refine ⟨fun q1 q2 h => qwFour_nought c p u v _ q1 q2 h, fun q1 q2 ha hb => ?_, ?_, ?_,
    fun j => qw_unread c p j v⟩
  · exact qwMeet_nought c p u v _ q1 q2 (fun ⟨h1, _⟩ => h1.elim ha hb)
  · intro o h
    exact qw_part_miss c u o h
  · intro o h
    obtain ⟨⟨j, h1, h2, h3, h4⟩, ⟨j', h1', h2', h3', h4'⟩⟩ := qw_meet_succ c u o h
    exact ⟨⟨j, h1, h2, h3, by rw [h4, vadd_ahead]⟩, ⟨j', h1', h2', h3', by rw [h4', vadd_behind]⟩⟩

/-- The same with the second way carrying, the ways' places exchanged. -/
theorem the_quarter_words_32_branches_are_all_of_its_run_the_second_way_carrying (c : Fin 3) (p : V3) (u : Bool)
    (v : Num4) :
    (∀ q1 q2, ¬ (q1 = p ∧ (qwMeetOff c (APFOne.TubeForm.vsub q2 p) ∨ qwPartOff c (APFOne.TubeForm.vsub q2 p))) →
      qwFourSecond c p u v (readCoin c p) q1 q2 = APFPaper6.TwoWaysGrid.zeroJ) ∧
    (∀ q1 q2, q1 ≠ ahead (c + 2) p → q1 ≠ behind (c + 2) p →
      qwMeetSecond c p u v (readCoin c p) q1 q2 = APFPaper6.TwoWaysGrid.zeroJ) ∧
    (∀ o, qwPartOff c o → ∃ j : Fin 32, (qwBranch c j).1 = false ∧ (qwBranch c j).2.1 = u ∧ (qwBranch c j).2.2.1 = o) ∧
    (∀ o, qwMeetOff c o →
      (∃ j : Fin 32, (qwBranch c j).1 = true ∧ (qwBranch c j).2.1 = u ∧ (qwBranch c j).2.2.1 = o ∧
        APFOne.TubeForm.vadd p (qwBranch c j).2.2.2.1 = ahead (c + 2) p) ∧
      (∃ j : Fin 32, (qwBranch c j).1 = true ∧ (qwBranch c j).2.1 = u ∧ (qwBranch c j).2.2.1 = o ∧
        APFOne.TubeForm.vadd p (qwBranch c j).2.2.2.1 = behind (c + 2) p)) ∧
    (∀ j : Fin 32,
      if (qwBranch c j).1 then
        (if (qwBranch c j).2.2.2.2 then
          (qwMeetSecond c p (qwBranch c j).2.1 v (readCoin c p) (APFOne.TubeForm.vadd p (qwBranch c j).2.2.2.1)
            (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1)).2
          else (qwMeetSecond c p (qwBranch c j).2.1 v (readCoin c p) (APFOne.TubeForm.vadd p (qwBranch c j).2.2.2.1)
            (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1)).1) = ⟨0, 0, 0, 0⟩
      else
        cpart (!(qwBranch c j).2.2.2.2) (qwFourSecond c p (qwBranch c j).2.1 v (readCoin c p) p
          (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1)).1 = 0 ∧
        cpart (!(qwBranch c j).2.2.2.2) (qwFourSecond c p (qwBranch c j).2.1 v (readCoin c p) p
          (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1)).2 = 0) := by
  refine ⟨fun q1 q2 h => qwFourSecond_nought c p u v _ q1 q2 h, fun q1 q2 ha hb => ?_, ?_, ?_,
    fun j => qw_unread_second c p j v⟩
  · exact qwMeetSecond_nought c p u v _ q1 q2 (fun ⟨h1, _⟩ => h1.elim ha hb)
  · intro o h
    exact qw_part_miss c u o h
  · intro o h
    obtain ⟨⟨j, h1, h2, h3, h4⟩, ⟨j', h1', h2', h3', h4'⟩⟩ := qw_meet_succ c u o h
    exact ⟨⟨j, h1, h2, h3, by rw [h4, vadd_ahead]⟩, ⟨j', h1', h2', h3', by rw [h4', vadd_behind]⟩⟩

end APFOne.QuarterAll

/-
name: APFSib_what_the_fold_leaves_out_of_a_raw_joint_is_what_is_as_it_was_after_both_step_and_if_what_two_hold_re_enters_then_a_turn_of_either_is_the_same
title: What the fold leaves out of a raw joint is what is as it was after both step, and if what two hold re-enters then, a turn of either is the same
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, what P10 leaves out is what stands still, Closet 18abe44aa, 22 December 2026, on the author's word to him of 21:18, "Read the logbook again"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. what_the_fold_leaves_out_is_what_stands_still: on all sixteen coordinates, a raw joint is as it was after both have taken their own step exactly when its fold is nought.
 2. and_the_rest_is_turned_over: the fold of a joint goes to its reverse.
 3. what_stands_still_holds_nothing to both_is_a_half_turn: if a reading adds, and wherever it reads something some yes or no of it re-enters when both step (`IsHeld`), then it is read off the fold,
    on a pair off `pairOf`, a turn of either is one and the same change, and a step of both turns it over. Any records may be kept.
 4. it_is_exactly_as_strong: where only nought doubles to nought, and with no record in the way, the condition and the one shared turn are the same.
 5. no_rival_is_held, on_one_pair: five rivals on file fail it, two of them on one pair. the_joint_is_held: the fold itself passes.
 6. one_at_a_time_the_mirror_passes: if only one of the two steps while the other stays, the mirror re-enters as well.
note: That what two hold is held in this sense, sums and all, along a step of both, is a premise. Auditor 297A keeps it in the charge of P10. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_BothOfTwoStepRawJointsSideBySideAndAReadingThatReEntersWhenBothStep

set_option autoImplicit false

namespace APFSib.WhatStandsStill

open APFOccupant.RankFour APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFSib.Basement

theorem block_still (x : Joint) : knockA (knockB x) = x ↔ fold x = 0 := by
  constructor
  · intro h
    have h1 := congrArg Joint.a h; have h2 := congrArg Joint.b h
    simp only [knockA, knockB] at h1 h2
    apply Zsqrtd.ext <;> simp [fold] <;> omega
  · intro h
    have h1 := congrArg Zsqrtd.re h; have h2 := congrArg Zsqrtd.im h
    simp [fold] at h1 h2
    ext <;> simp [knockA, knockB] <;> omega

theorem num_zero (u v : GaussianInt) : numOf u v = ⟨0,0,0,0⟩ ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have h1 := congrArg Num4.r h; have h2 := congrArg Num4.x h; have h3 := congrArg Num4.y h; have h4 := congrArg Num4.z h
    simp only [numOf] at h1 h2 h3 h4
    exact ⟨Zsqrtd.ext h1 h2, Zsqrtd.ext h3 h4⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- **What P10 leaves out is exactly what stands still.** On every raw joint, all sixteen coordinates: it is as
it was after both of the two take their own step, if and only if its fold is nought. -/
theorem what_the_fold_leaves_out_is_what_stands_still (R : Raw4) : both R = R ↔ fold4 R = nought := by
  have e : both R = R ↔ (knockA (knockB R.b00) = R.b00 ∧ knockA (knockB R.b01) = R.b01 ∧
      knockA (knockB R.b10) = R.b10 ∧ knockA (knockB R.b11) = R.b11) := by
    constructor
    · intro h
      exact ⟨congrArg Raw4.b00 h, congrArg Raw4.b01 h, congrArg Raw4.b10 h, congrArg Raw4.b11 h⟩
    · rintro ⟨h0, h1, h2, h3⟩
      exact Raw4.ext h0 h1 h2 h3
  rw [e, block_still, block_still, block_still, block_still]
  unfold fold4 nought
  rw [Prod.mk.injEq, num_zero, num_zero]; tauto

/-- And what is not left out is turned over by it: the fold of any raw joint goes to its reverse. -/
theorem and_the_rest_is_turned_over (R : Raw4) : fold4 (both R) = jquarter (jquarter (fold4 R)) := by
  rw [both, (both_ways_knocks_fold_to_the_joints_quarter_turn _).1, (both_ways_knocks_fold_to_the_joints_quarter_turn _).2]

section

variable {W : Type*} [AddCommGroup W]

theorem re_entering_does_not_stand_still {f : ℕ → Bool} (h : ReEnters f) : f 1 ≠ f 0 := by
  have t := h 0
  intro e
  rw [zero_add, e] at t
  revert t
  cases f 0 <;> decide

theorem crossed (b : Bool) : LawsOfForm.value (LawsOfForm.Form.cross (LawsOfForm.normal b)) = !b := by
  cases b <;> rfl

/-- So a joint that stands still holds nothing. -/
theorem what_stands_still_holds_nothing {Rec : Type*} {allows : Rec → Raw4 → Prop} {K : Finset Rec} {J : Raw4 → W}
    (h : IsHeld allows K J) (R : Raw4) (still : both R = R) : J R = 0 := by
  by_contra n
  obtain ⟨d, -, re⟩ := h R n
  apply re_entering_does_not_stand_still re
  simp [still]

theorem zero_of_adds {J : Raw4 → W} (a : Adds J) (R : Raw4) : J (neg4 R) = -J R := by
  let z : Raw4 := ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩
  have hz : J z = 0 := by
    have t := a z z
    have e : add4 z z = z := by simp [add4, add1, z]
    rw [e] at t; exact (left_eq_add.mp t)
  have t := a (neg4 R) R
  have e : add4 (neg4 R) R = z := by simp [add4, add1, neg4, neg1, z]
  rw [e, hz] at t
  exact eq_neg_of_add_eq_zero_left t.symm

/-- **It is read off `pairOf`'s joint, and nothing more is in it.** Two raw joints with one fold hold the same. -/
theorem it_is_read_off_the_joint {Rec : Type*} {allows : Rec → Raw4 → Prop} {K : Finset Rec} {J : Raw4 → W}
    (a : Adds J) (h : IsHeld allows K J) (R S : Raw4) (e : fold4 R = fold4 S) : J R = J S := by
  have d : fold4 (add4 R (neg4 S)) = nought := by
    have f0 := congrArg (fun T : Joint2 => T.1.r) e; have f1 := congrArg (fun T : Joint2 => T.1.x) e
    have f2 := congrArg (fun T : Joint2 => T.1.y) e; have f3 := congrArg (fun T : Joint2 => T.1.z) e
    have f4 := congrArg (fun T : Joint2 => T.2.r) e; have f5 := congrArg (fun T : Joint2 => T.2.x) e
    have f6 := congrArg (fun T : Joint2 => T.2.y) e; have f7 := congrArg (fun T : Joint2 => T.2.z) e
    simp only [fold4, numOf, fold] at f0 f1 f2 f3 f4 f5 f6 f7
    refine Prod.ext ?_ ?_ <;> ext <;> simp only [fold4, numOf, fold, add4, neg4, add1, neg1, nought] <;> omega
  have z := what_stands_still_holds_nothing h _ ((what_the_fold_leaves_out_is_what_stands_still _).2 d)
  rw [a, zero_of_adds a] at z
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact z)

/-- On a pair, what they hold is fixed by `pairOf` of their two numbers. -/
theorem on_a_pair {Rec : Type*} {allows : Rec → Raw4 → Prop} {K : Finset Rec} {J : Raw4 → W}
    (a : Adds J) (h : IsHeld allows K J) (x y u v : Num4) (e : pairOf x y = pairOf u v) :
    J (raw4 x y) = J (raw4 u v) := by
  apply it_is_read_off_the_joint a h
  rw [the_fold_of_the_raw_pair_is_the_paper_6_pair, the_fold_of_the_raw_pair_is_the_paper_6_pair, e]

/-- **A turn of either is one and the same change of what they hold,** on every raw joint. -/
theorem a_turn_of_either {Rec : Type*} {allows : Rec → Raw4 → Prop} {K : Finset Rec} {J : Raw4 → W}
    (a : Adds J) (h : IsHeld allows K J) (R : Raw4) : J (knockFirst R) = J (knockSecond R) := by
  apply it_is_read_off_the_joint a h
  rw [(both_ways_knocks_fold_to_the_joints_quarter_turn R).1, (both_ways_knocks_fold_to_the_joints_quarter_turn R).2]

/-- **Record 235:** a quarter turn of both is a half turn of the joint. -/
theorem both_is_a_half_turn {Rec : Type*} {allows : Rec → Raw4 → Prop} {K : Finset Rec} {J : Raw4 → W}
    (a : Adds J) (h : IsHeld allows K J) (R : Raw4) : J (both R) = -J R := by
  have s : both (add4 R (both R)) = add4 R (both R) := by
    simp only [both, add4, add1, knockFirst, knockSecond, knockA, knockB]
    (ext <;> (simp; try ring))
  have z := what_stands_still_holds_nothing h _ s
  rw [a] at z
  exact eq_neg_of_add_eq_zero_right z

/-- **And no less is asked than that.** Where only nought doubles to nought, what adds and has one shared turn
is held in this sense, with no record in the way. So the premise is exactly as strong as the shared turn. -/
theorem it_is_exactly_as_strong (double : ∀ w : W, w + w = 0 → w = 0) {J : Raw4 → W} (a : Adds J) :
    IsHeld (fun (_ : Empty) (_ : Raw4) => True) ∅ J ↔ ∀ R, J (knockFirst R) = J (knockSecond R) := by
  classical
  constructor
  · intro h; exact a_turn_of_either a h
  · intro s R n
    have half : ∀ S, J (both S) = -J S := by
      intro S
      have e : knockSecond (knockSecond S) = neg4 S := by
        simp only [knockSecond, knockB, neg4, neg1]
      rw [both, s, e, zero_of_adds a]
    refine ⟨fun w => decide (w = J R), fun _ => by simp [APFPaper1.RecordOccupant.allowed], ?_⟩
    have two : ∀ t, J (both^[t] R) = J R ∨ J (both^[t] R) = -J R := by
      intro t
      induction t with
      | zero => left; rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', half]
        rcases ih with e | e
        · right; rw [e]
        · left; rw [e, neg_neg]
    have ne : -J R ≠ J R := by
      intro e
      apply n; apply double
      nth_rewrite 1 [← e]; exact neg_add_cancel _
    intro t
    show decide (J (both^[t+1] R) = J R) = _
    rw [Function.iterate_succ_apply', half, crossed]
    rcases two t with e | e
    · have x : decide (-J (both^[t] R) = J R) = false := by rw [e]; exact decide_eq_false ne
      have y : decide (J (both^[t] R) = J R) = true := by rw [e]; exact decide_eq_true rfl
      rw [x]; exact (congrArg Bool.not y).symm
    · have x : decide (-J (both^[t] R) = J R) = true := by rw [e, neg_neg]; exact decide_eq_true rfl
      have y : decide (J (both^[t] R) = J R) = false := by rw [e]; exact decide_eq_false ne
      rw [x]; exact (congrArg Bool.not y).symm

/-- Whatever holds something in a joint that stands still is not held, whatever records are kept. -/
theorem not_held {Rec : Type*} (allows : Rec → Raw4 → Prop) (K : Finset Rec) {J : Raw4 → W} (R : Raw4)
    (still : both R = R) (n : J R ≠ 0) : ¬ IsHeld allows K J := fun h => n (what_stands_still_holds_nothing h R still)

end

theorem pairAndNext_stands_still : both pairAndNext = pairAndNext := rfl

/-- The mirror; Seeker 339's two rings; both sheets; Void's product with the first sign; and Void's
reader with four headings (`readWith i`, PortSelection316's rival). None is held. -/
theorem no_rival_is_held {Rec : Type*} (allows : Rec → Raw4 → Prop) (K : Finset Rec) :
    ¬ IsHeld allows K mirror ∧ ¬ IsHeld allows K mirrorOnTwoRings ∧ ¬ IsHeld allows K bothSheets ∧
    ¬ IsHeld allows K withTheFirstSign ∧ ¬ IsHeld allows K voidsFourHeadings :=
  ⟨not_held _ _ pairAndNext pairAndNext_stands_still (by decide),
   not_held _ _ pairAndNext pairAndNext_stands_still (by decide),
   not_held _ _ pairAndNext pairAndNext_stands_still (by intro h; exact absurd (congrArg Prod.snd h) (by decide)),
   not_held _ _ pairAndNext pairAndNext_stands_still (by decide),
   not_held _ _ pairAndNext pairAndNext_stands_still (by decide)⟩

/-- Two of them fail on one pair already, with no sum: two alike, both take their step, and what is read is as it was. -/
theorem on_one_pair : mirror (both (raw4 u u)) = mirror (raw4 u u) ∧
    voidsFourHeadings (both (raw4 u u)) = voidsFourHeadings (raw4 u u) ∧
    fold4 (both (raw4 u u)) ≠ fold4 (raw4 u u) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  exact absurd (congrArg (fun T : Joint2 => T.1.x) h) (by decide)

/-- `pairOf`'s joint itself is held, and holds something. -/
theorem the_joint_is_held (R : Raw4) (n : fold4 R ≠ nought) :
    ∃ d : Joint2 → Bool, ReEnters (fun t => d (fold4 (both^[t] R))) := by
  classical
  have q : ∀ T : Joint2, jquarter (jquarter (jquarter (jquarter T))) = T := by
    intro T; simp [jquarter, quarter]
  refine ⟨fun w => decide (w = fold4 R), ?_⟩
  have ne : jquarter (jquarter (fold4 R)) ≠ fold4 R := by
    intro e; apply n
    have f0 := congrArg (fun T : Joint2 => T.1.r) e; have f1 := congrArg (fun T : Joint2 => T.1.x) e
    have f2 := congrArg (fun T : Joint2 => T.1.y) e; have f3 := congrArg (fun T : Joint2 => T.1.z) e
    have f4 := congrArg (fun T : Joint2 => T.2.r) e; have f5 := congrArg (fun T : Joint2 => T.2.x) e
    have f6 := congrArg (fun T : Joint2 => T.2.y) e; have f7 := congrArg (fun T : Joint2 => T.2.z) e
    simp only [jquarter, quarter] at f0 f1 f2 f3 f4 f5 f6 f7
    refine Prod.ext ?_ ?_ <;> ext <;> simp only [nought] <;> omega
  have two : ∀ t, fold4 (both^[t] R) = fold4 R ∨ fold4 (both^[t] R) = jquarter (jquarter (fold4 R)) := by
    intro t
    induction t with
    | zero => left; rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', and_the_rest_is_turned_over]
      rcases ih with e | e
      · right; rw [e]
      · left; rw [e, q]
  intro t
  show decide (fold4 (both^[t+1] R) = fold4 R) = _
  rw [Function.iterate_succ_apply', and_the_rest_is_turned_over, crossed]
  rcases two t with e | e
  · have x : decide (jquarter (jquarter (fold4 (both^[t] R))) = fold4 R) = false := by rw [e]; exact decide_eq_false ne
    have y : decide (fold4 (both^[t] R) = fold4 R) = true := by rw [e]; exact decide_eq_true rfl
    rw [x]; exact (congrArg Bool.not y).symm
  · have x : decide (jquarter (jquarter (fold4 (both^[t] R))) = fold4 R) = true := by rw [e, q]; exact decide_eq_true rfl
    have y : decide (fold4 (both^[t] R) = fold4 R) = false := by rw [e]; exact decide_eq_false ne
    rw [x]; exact (congrArg Bool.not y).symm

/-- Void's rival as Void writes it (`DutyTrace316.readWith i`): the product, and i times the first less the two
cross terms plus the last. On the tree's block it is (a - d) + (a + d)i, the two corners a and d and no more. The
builder had matched the two by hand (MSG 633, section 6). -/
theorem voids_rival_is_the_two_agreements (x : Joint) :
    fold x + ((x.a - x.b - x.c + x.d : ℤ) : GaussianInt) * ⟨0, 1⟩ = ⟨x.a - x.d, x.a + x.d⟩ ∧
    voidsFourHeadings (on x) = (x.a - x.d, x.a + x.d) := by
  refine ⟨?_, rfl⟩
  apply Zsqrtd.ext <;> (simp [fold]; try ring)

/-- Void's three stops: entry, after the first, after both. It reads 2i, -2 and 2i again, and the product -2i at the last. -/
theorem at_voids_three_stops :
    voidsFourHeadings (raw4 u u) = (0, 2) ∧ voidsFourHeadings (knockFirst (raw4 u u)) = (-2, 0) ∧
    voidsFourHeadings (both (raw4 u u)) = (0, 2) ∧ fold (both (raw4 u u)).b00 = ⟨0, -2⟩ := ⟨rfl, rfl, rfl, rfl⟩

theorem mirror_steps (R : Raw4) : mirror (knockFirst (knockFirst R)) = -mirror R ∧ mirror (knockSecond (knockSecond R)) = -mirror R := by
  constructor <;> refine Prod.ext ?_ ?_ <;> simp [mirror, knockFirst, knockSecond, knockA, knockB] <;> ring

theorem mirror_moves (R : Raw4) (n : mirror R ≠ 0) :
    (mirror (knockFirst R) ≠ mirror R ∧ mirror (knockFirst R) ≠ -mirror R) ∧
    (mirror (knockSecond R) ≠ mirror R ∧ mirror (knockSecond R) ≠ -mirror R) := by
  have key : ∀ x y : ℤ, (x, y) ≠ (0 : ℤ × ℤ) → ¬ (-y = x ∧ x = y) ∧ ¬ (y = x ∧ -x = y) := by
    intro x y h
    constructor <;> rintro ⟨p, q⟩ <;> apply h <;> refine Prod.ext ?_ ?_ <;> simp <;> omega
  have k := key _ _ n
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro e <;>
    have e1 := congrArg Prod.fst e <;> have e2 := congrArg Prod.snd e <;>
    simp [mirror, knockFirst, knockSecond, knockA, knockB] at e1 e2 k <;> omega

/-- **The control.** If the own re-entry of the two is one of them stepping while the other stays, the mirror re-enters
too, along either one's step. So the reading that both take their step is what does the work. -/
theorem one_at_a_time_the_mirror_passes (R : Raw4) (n : mirror R ≠ 0) :
    (∃ d : ℤ × ℤ → Bool, ReEnters (fun t => d (mirror (knockFirst^[t] R)))) ∧
    (∃ d : ℤ × ℤ → Bool, ReEnters (fun t => d (mirror (knockSecond^[t] R)))) := by
  have run : ∀ k : Raw4 → Raw4, (∀ S, mirror (k (k S)) = -mirror S) → mirror (k R) ≠ mirror R → mirror (k R) ≠ -mirror R →
      ∃ d : ℤ × ℤ → Bool, ReEnters (fun t => d (mirror (k^[t] R))) := by
    intro k two a b
    let d : ℤ × ℤ → Bool := fun w => decide (w = mirror R ∨ w = -mirror R)
    refine ⟨d, ?_⟩
    have neg : ∀ w, d (-w) = d w := by
      intro w
      apply decide_eq_decide.mpr
      constructor <;> rintro (h | h)
      · right; rw [← h, neg_neg]
      · left; exact neg_injective h
      · right; rw [h]
      · left; rw [h, neg_neg]
    have next : ∀ t, d (mirror (k^[t+2] R)) = d (mirror (k^[t] R)) := by
      intro t; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', two, neg]
    have d0 : d (mirror R) = true := decide_eq_true (Or.inl rfl)
    have d1 : d (mirror (k R)) = false := decide_eq_false (by rintro (h | h); exacts [a h, b h])
    have all : ∀ t, d (mirror (k^[t] R)) = true ∧ d (mirror (k^[t+1] R)) = false ∨
        d (mirror (k^[t] R)) = false ∧ d (mirror (k^[t+1] R)) = true := by
      intro t
      induction t with
      | zero => left; exact ⟨d0, d1⟩
      | succ t ih =>
        rcases ih with ⟨x, y⟩ | ⟨x, y⟩
        · right; exact ⟨y, (next t).trans x⟩
        · left; exact ⟨y, (next t).trans x⟩
    intro t
    show d (mirror (k^[t+1] R)) = _
    rw [crossed]
    rcases all t with ⟨x, y⟩ | ⟨x, y⟩
    · rw [y]; exact (congrArg Bool.not x).symm
    · rw [y]; exact (congrArg Bool.not x).symm
  exact ⟨run _ (fun S => (mirror_steps S).1) (mirror_moves R n).1.1 (mirror_moves R n).1.2,
    run _ (fun S => (mirror_steps S).2) (mirror_moves R n).2.1 (mirror_moves R n).2.2⟩

end APFSib.WhatStandsStill

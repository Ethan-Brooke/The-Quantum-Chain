/-
name: APFBuilder_held_in_rings_of_which_the_same_ones_take_each_ones_step_what_two_hold_of_the_raw_joint_turns_once_forward_with_either_and_is_read_off_the_paper_6_joint
title: Held in rings, of which the same ones take each one's step, what two hold of the raw joint turns once forward with either, and is read off the Paper 6 joint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/605, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Take row 557's raw joint, before the fold. Let what two hold of it be held in a list of held rings, and let what is held of a
    sum be the sum. When one of the two takes its own step, let the rings that are its own take one knock and every other ring
    stay, the same rings at its next step. Then what they hold takes one quarter turn forward. Two knocks are the minus on the
    raw joint, so that the total reverses is not a premise.
 2. So a turn of either of the two is a turn of what they hold, the same way round: P10's second sentence.
 3. What they hold is the fold of row 557, up to one fixed number. The fold is not a premise.
 4. On the two occupants' own held families, a knock of the one's rings is the raw knock, and what they hold is one fixed number
    times the product of their numbers.
 5. On all sixteen coordinates, what they hold is read off the Paper 6 joint, which for two ways' numbers is pairOf.
 6. It can be met, by rings that hold something. 7. Under the opposite rule nothing is held, whichever rings it is held in.
 8. If the rings may be chosen afresh at each step, the opposite rule passes, in actual held rings.
note: Which rings are the one's own is not said, and the rings that stay read nought together. Used beside row 557: P10's first sentence (sums); P3 and P5 (what is held at a place is held in contexts, and a context is held rings, read as the number of its ways); every ring at a place is held; and record 247, said of each ring. Whether record 247 may be said of the rings of a joint is asked of the Auditor. Nothing is shown of B06's actual joint, of a paid preparation, or that something is held. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_WhatTwoHoldOfTheRawJointHeldInRingsAndOnesOwnStepOnThem

set_option autoImplicit false

namespace Builder.ThroughTheCuts605

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

open APFSib.OneStepOrNone APFOccupant.TwoOccupants APFOccupant.RankFour APFPaper6.TurnRule3

open APFPaper6.TwoWays hiding quarter

theorem reading_perm {s t : FamilyN 1} (h : s.Perm t) : reading s 0 = reading t 0 := by
  unfold reading tallyN
  rw [(h.map waysN).sum_eq]

theorem nought_is_held_of_nought {M : Type*} {pl : M → M → M} {z : M} (hz : pl z z = z) {J : InRings M}
    (ha : Adds pl J) : J.number z = 0 := by
  have h := ha z z
  rw [hz] at h
  linear_combination -h

/-- **1. The step, on any raw joint on which two knocks are the minus.** The total is not assumed to reverse: that is the raw
joint's own. The rings that stay read nought together, and what is held takes one quarter turn forward. -/
theorem one_step_is_a_quarter_turn {M : Type*} {pl : M → M → M} {z : M} {k : M → M} (hz : pl z z = z)
    (hk : ∀ x, pl x (k (k x)) = z) (J : InRings M) (ha : Adds pl J) (h : OwnStep k J) (x : M) :
    J.number (k x) = quarter * J.number x := by
  obtain ⟨own, rest, hp, h1, h2⟩ := h x
  have hs : settled own := fun c hc => J.held x c (hp.subset (List.mem_append_left _ hc))
  have e0 : J.number x = reading (own ++ rest) 0 := (reading_perm hp).symm
  have rev : J.number (k (k x)) = -J.number x := by
    have t := ha x (k (k x))
    rw [hk, nought_is_held_of_nought hz ha] at t
    linear_combination -t
  rw [h1, e0]
  exact (Auditor267.held_lists own rest hs (by rw [← h2, rev, e0])).2

/-- On row 557's raw block, two knocks of either are the minus. -/
theorem two_knocks_are_the_minus (x : Joint) :
    plus x (knockA (knockA x)) = ⟨0, 0, 0, 0⟩ ∧ plus x (knockB (knockB x)) = ⟨0, 0, 0, 0⟩ := by
  constructor <;> ext <;> simp [plus, knockA, knockB]

/-- **2. P10's second sentence on the raw block:** a turn of either of the two is a turn of what they hold, the same way round. -/
theorem a_turn_of_either (J : InRings Joint) (ha : Adds plus J) (h1 : OwnStep knockA J) (h2 : OwnStep knockB J) (x : Joint) :
    J.number (knockA x) = quarter * J.number x ∧ J.number (knockB x) = quarter * J.number x :=
  ⟨one_step_is_a_quarter_turn (z := ⟨0, 0, 0, 0⟩) (by simp [plus]) (fun x => (two_knocks_are_the_minus x).1) J ha h1 x,
    one_step_is_a_quarter_turn (z := ⟨0, 0, 0, 0⟩) (by simp [plus]) (fun x => (two_knocks_are_the_minus x).2) J ha h2 x⟩

/-- On the raw block, whatever adds and takes a quarter turn at either knock is the fold, up to one fixed number. -/
theorem adding_and_turning_is_the_fold (g : Joint → G) (ga : ∀ x y, g (plus x y) = g x + g y)
    (k1 : ∀ x, g (knockA x) = quarter * g x) (k2 : ∀ x, g (knockB x) = quarter * g x) (x : Joint) :
    g x = g ⟨1, 0, 0, 0⟩ * fold x := by
  let f : ℤ × ℤ × ℤ × ℤ →+ G := AddMonoidHom.mk' (fun v => g ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩) fun v w =>
    ga ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩ ⟨w.1, w.2.1, w.2.2.1, w.2.2.2⟩
  have b : g ⟨0, 1, 0, 0⟩ = quarter * g ⟨1, 0, 0, 0⟩ := by simpa [knockA] using k1 ⟨1, 0, 0, 0⟩
  have c : g ⟨0, 0, 1, 0⟩ = quarter * g ⟨1, 0, 0, 0⟩ := by simpa [knockB] using k2 ⟨1, 0, 0, 0⟩
  have d : g ⟨0, 0, 0, 1⟩ = quarter * g ⟨0, 0, 1, 0⟩ := by simpa [knockA] using k1 ⟨0, 0, 1, 0⟩
  have s : ((x.a, x.b, x.c, x.d) : ℤ × ℤ × ℤ × ℤ) = x.a • ((1, 0, 0, 0) : ℤ × ℤ × ℤ × ℤ) +
      x.b • ((0, 1, 0, 0) : ℤ × ℤ × ℤ × ℤ) + x.c • ((0, 0, 1, 0) : ℤ × ℤ × ℤ × ℤ) +
      x.d • ((0, 0, 0, 1) : ℤ × ℤ × ℤ × ℤ) := by simp
  have e : g x = f (x.a, x.b, x.c, x.d) := rfl
  rw [e, s, map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
  change x.a • g ⟨1, 0, 0, 0⟩ + x.b • g ⟨0, 1, 0, 0⟩ + x.c • g ⟨0, 0, 1, 0⟩ + x.d • g ⟨0, 0, 0, 1⟩ = _
  rw [d, b, c]
  have ff : fold x = (x.a : G) - x.d + quarter * (x.b + x.c) := by
    apply Zsqrtd.ext <;> simp [fold, quarter]
  have q : quarter * quarter = -1 := by decide
  rw [ff]
  simp only [zsmul_eq_mul]
  linear_combination (x.d * g ⟨1, 0, 0, 0⟩) * q

/-- **3. So what they hold is row 557's fold, up to one fixed number.** The fold is not a premise. -/
theorem it_is_the_fold (J : InRings Joint) (ha : Adds plus J) (h1 : OwnStep knockA J) (h2 : OwnStep knockB J) (x : Joint) :
    J.number x = J.number ⟨1, 0, 0, 0⟩ * fold x :=
  adding_and_turning_is_the_fold J.number ha (fun x => (a_turn_of_either J ha h1 h2 x).1)
    (fun x => (a_turn_of_either J ha h1 h2 x).2) x

/-- **4. On the two occupants' own held families.** Their raw joint is that of their two numbers. A knock of the first's rings is
the raw knock, and what they hold is one fixed number times the product. -/
theorem on_held_families (J : InRings Joint) (ha : Adds plus J) (h1 : OwnStep knockA J) (h2 : OwnStep knockB J)
    {s t : FamilyN 1} (hs : settled s) (ht : settled t) :
    rawOf (reading (advance s) 0) (reading t 0) = knockA (rawOf (reading s 0) (reading t 0)) ∧
    rawOf (reading s 0) (reading (advance t) 0) = knockB (rawOf (reading s 0) (reading t 0)) ∧
    J.number (rawOf (reading s 0) (reading t 0)) = J.number ⟨1, 0, 0, 0⟩ * (reading s 0 * reading t 0) := by
  have es : reading (advance s) 0 = quarter * reading s 0 := step s hs 0
  have et : reading (advance t) 0 = quarter * reading t 0 := step t ht 0
  refine ⟨?_, ?_, ?_⟩
  · rw [es]; ext <;> simp [rawOf, knockA, quarter]
  · rw [et]; ext <;> simp [rawOf, knockB, quarter]
  · rw [it_is_the_fold J ha h1 h2]
    congr 1
    apply Zsqrtd.ext <;> simp [fold, rawOf] <;> ring

/-- **5. On all sixteen coordinates.** What two occupants of two headings hold, in whatever rings, is read off the Paper 6 joint: raw
joints with the same fold hold the same, and a turn of either way is a turn of it. -/
theorem on_the_four_blocks (J : InRings Raw4) (ha : Adds plus4 J) (h1 : OwnStep knockFirst J) (h2 : OwnStep knockSecond J) :
    (∀ R, J.number (knockFirst R) = quarter * J.number R ∧ J.number (knockSecond R) = quarter * J.number R) ∧
    ∃ c : Fin 4 → G, ∀ R, J.number R = c 0 * fold R.b00 + c 1 * fold R.b01 + c 2 * fold R.b10 + c 3 * fold R.b11 := by
  let o : Joint := ⟨0, 0, 0, 0⟩
  have m : ∀ x : Joint, plus x (knockA (knockA x)) = o ∧ plus x (knockB (knockB x)) = o := two_knocks_are_the_minus
  have t1 : ∀ R, J.number (knockFirst R) = quarter * J.number R :=
    one_step_is_a_quarter_turn (z := ⟨o, o, o, o⟩) (by simp [plus4, plus, o])
      (fun R => by simp only [plus4, knockFirst, (m _).1]) J ha h1
  have t2 : ∀ R, J.number (knockSecond R) = quarter * J.number R :=
    one_step_is_a_quarter_turn (z := ⟨o, o, o, o⟩) (by simp [plus4, plus, o])
      (fun R => by simp only [plus4, knockSecond, (m _).2]) J ha h2
  refine ⟨fun R => ⟨t1 R, t2 R⟩, ?_⟩
  have ka0 : knockA o = o := by simp [knockA, o]
  have kb0 : knockB o = o := by simp [knockB, o]
  have p0 : plus o o = o := by simp [plus, o]
  have b0 := adding_and_turning_is_the_fold (fun x => J.number ⟨x, o, o, o⟩) (fun x y => by rw [← ha]; simp only [plus4, p0])
    (fun x => by rw [← t1]; simp only [knockFirst, ka0]) (fun x => by rw [← t2]; simp only [knockSecond, kb0])
  have b1 := adding_and_turning_is_the_fold (fun x => J.number ⟨o, x, o, o⟩) (fun x y => by rw [← ha]; simp only [plus4, p0])
    (fun x => by rw [← t1]; simp only [knockFirst, ka0]) (fun x => by rw [← t2]; simp only [knockSecond, kb0])
  have b2 := adding_and_turning_is_the_fold (fun x => J.number ⟨o, o, x, o⟩) (fun x y => by rw [← ha]; simp only [plus4, p0])
    (fun x => by rw [← t1]; simp only [knockFirst, ka0]) (fun x => by rw [← t2]; simp only [knockSecond, kb0])
  have b3 := adding_and_turning_is_the_fold (fun x => J.number ⟨o, o, o, x⟩) (fun x y => by rw [← ha]; simp only [plus4, p0])
    (fun x => by rw [← t1]; simp only [knockFirst, ka0]) (fun x => by rw [← t2]; simp only [knockSecond, kb0])
  refine ⟨![J.number ⟨⟨1, 0, 0, 0⟩, o, o, o⟩, J.number ⟨o, ⟨1, 0, 0, 0⟩, o, o⟩, J.number ⟨o, o, ⟨1, 0, 0, 0⟩, o⟩,
    J.number ⟨o, o, o, ⟨1, 0, 0, 0⟩⟩], fun R => ?_⟩
  have s : R = plus4 (plus4 (plus4 ⟨R.b00, o, o, o⟩ ⟨o, R.b01, o, o⟩) ⟨o, o, R.b10, o⟩) ⟨o, o, o, R.b11⟩ := by
    ext <;> simp [plus4, plus, o]
  conv_lhs => rw [s, ha, ha, ha]
  rw [b0 R.b00, b1 R.b01, b2 R.b10, b3 R.b11]
  simp

/-- So raw joints with the same Paper 6 joint hold the same; for two ways' numbers that joint is `pairOf`. -/
theorem read_off_the_paper_6_joint (J : InRings Raw4) (ha : Adds plus4 J) (h1 : OwnStep knockFirst J)
    (h2 : OwnStep knockSecond J) (R S : Raw4) (e : fold4 R = fold4 S) : J.number R = J.number S := by
  obtain ⟨-, c, hc⟩ := on_the_four_blocks J ha h1 h2
  simp only [fold4, numOf, Prod.mk.injEq, Num4.mk.injEq] at e
  have e0 : fold R.b00 = fold S.b00 := Zsqrtd.ext e.1.1 e.1.2.1
  have e1 : fold R.b01 = fold S.b01 := Zsqrtd.ext e.1.2.2.1 e.1.2.2.2
  have e2 : fold R.b10 = fold S.b10 := Zsqrtd.ext e.2.1 e.2.2.1
  have e3 : fold R.b11 = fold S.b11 := Zsqrtd.ext e.2.2.2.1 e.2.2.2.2
  rw [hc, hc, e0, e1, e2, e3]

theorem foldInRings_number (x : Joint) : foldInRings.number x = fold x * seed := (actualReadings (fold x)).2.2.2

theorem it_can_be_met : Adds plus foldInRings ∧ OwnStep knockA foldInRings ∧ OwnStep knockB foldInRings ∧
    foldInRings.number ⟨1, 0, 0, 0⟩ ≠ 0 := by
  have q : quarter * quarter = -1 := by decide
  have fa : ∀ x, fold (knockA x) = quarter * fold x := fun x => by
    apply Zsqrtd.ext <;> simp [fold, knockA, quarter] <;> ring
  have fb : ∀ x, fold (knockB x) = quarter * fold x := fun x => by
    apply Zsqrtd.ext <;> simp [fold, knockB, quarter] <;> ring
  have go : ∀ k : Joint → Joint, (∀ x, fold (k x) = quarter * fold x) → OwnStep k foldInRings := by
    intro k hk x
    have h := foldInRings.held x
    have e1 : reading (advance (foldInRings.rings x)) 0 = quarter * foldInRings.number x := step _ h 0
    have e2 : reading (advance (advance (foldInRings.rings x))) 0 = quarter * reading (advance (foldInRings.rings x)) 0 :=
      step _ (fixed h) 0
    refine ⟨foldInRings.rings x, [], by simp, ?_, ?_⟩
    · rw [List.append_nil, e1, foldInRings_number, foldInRings_number, hk]; ring
    · rw [List.append_nil, e2, e1, foldInRings_number, foldInRings_number, hk, hk]; ring
  refine ⟨fun x y => ?_, go _ fa, go _ fb, ?_⟩
  · rw [foldInRings_number, foldInRings_number, foldInRings_number, ← add_mul]
    congr 1
    apply Zsqrtd.ext <;> simp [fold, plus] <;> ring
  · rw [foldInRings_number]; decide

/-- **7. The opposite rule fails,** whichever rings it is held in. -/
theorem the_opposite_rule_is_nought (J : InRings Joint) (ha : Adds plus J) (h1 : OwnStep knockA J) (c : G)
    (hb : ∀ x, J.number x = c * backFold x) : c = 0 := by
  have t := one_step_is_a_quarter_turn (z := (⟨0, 0, 0, 0⟩ : Joint)) (by simp [plus]) (fun x => (two_knocks_are_the_minus x).1)
    J ha h1 ⟨1, 0, 0, 0⟩
  rw [hb, hb] at t
  have e1 : backFold (knockA ⟨1, 0, 0, 0⟩) = -quarter := by decide
  have e2 : backFold ⟨1, 0, 0, 0⟩ = 1 := by decide
  rw [e1, e2, mul_one] at t
  have q : quarter * c = 0 := only_nought _ (Or.inl (by linear_combination -t))
  exact (mul_eq_zero.mp q).resolve_left (by decide)

/-- **8. The same rings through two steps is what does it.** If the rings may be chosen afresh at each step, the opposite rule
passes in actual held rings, and it adds, and it holds something. -/
theorem chosen_afresh_the_opposite_rule_passes : Adds plus backInRings ∧ OwnStepOnce knockA backInRings ∧
    (∀ x, backInRings.number x = seed * backFold x) := by
  have q : quarter * quarter = -1 := by decide
  have num : ∀ x, backInRings.number x = seed * backFold x := by
    intro x
    show reading (image _ ++ image _) 0 = _
    rw [add, (actualReadings _).2.2.2, (actualReadings _).2.2.2]; ring
  have bk : ∀ x, backFold (knockA x) = -(quarter * backFold x) := fun x => by
    apply Zsqrtd.ext <;> simp [backFold, knockA, quarter] <;> ring
  refine ⟨fun x y => ?_, fun x => ⟨_, _, List.Perm.refl _, ?_⟩, num⟩
  · rw [num, num, num, ← mul_add]
    congr 1
    apply Zsqrtd.ext <;> simp [backFold, plus] <;> ring
  · have e : reading (advance (image (quarter * backFold x))) 0 = quarter * reading (image (quarter * backFold x)) 0 :=
      step _ (actualReadings _).2.2.1 0
    rw [num, add, e, (actualReadings _).2.2.2, (actualReadings _).2.2.2, bk]
    linear_combination (-(backFold x) * seed) * q

end Builder.ThroughTheCuts605

section Axioms

open Builder.ThroughTheCuts605

end Axioms

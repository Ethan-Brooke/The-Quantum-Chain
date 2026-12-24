/-
name: APFBuilder_on_any_number_of_rings_every_ruled_hold_of_either_of_two_goes_with_a_step_of_their_raw_joint_exactly_when_that_step_is_made_of_their_two_steps
title: On any number of rings, every ruled hold of either of two goes with a step of their raw joint exactly when that step is made of their two steps
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the author's word of 07:55, "We can prove this with math: A hold of either of the two is a hold of what they hold."; research, under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 Two occupants, any finite number of rings each.
 1. every_hold_of_either_goes_with_it_iff: a step of the whole raw joint goes with the knock of any one ring and the heading turn of any two, of either occupant, exactly when it is whole numbers of times no
    step, the one's, the other's, and both.
 2. a_turn_of_either: if the step of what they hold is so made and changing the two over is a hold of it, a turn of all the rings of either is the same.
 3. the_products_step_is_made_of_their_steps. the_mirror_is_made_of_their_steps: the mirror's is too, and changing the two over is no hold of it.
 4. in_her_control_the_step_is_its_own, the_raw_knock_is_its_own: the step of the reading M of row 4459, and the knock of the whole raw joint of two rings each in row 4515, are not so made.
 5. stays_on_its_block, alike_on_every_block, steps: the parts of the first.
note: So on the raw joint the premise is the whole content of the sentence, and neither premise of 2 can be dropped. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_AStepOfTheRawJointOfTwoOccupantsThatGoesWithTheRuledHoldsOfBoth
import Theorems.Thm_APFBuilder_if_a_knock_of_one_ring_and_a_heading_turn_of_the_first_occupant_are_holds_of_what_two_hold_the_conditions_give_one_shared_turn_on_any_number_of_rings
import Theorems.Thm_APFBuilder_if_the_step_of_what_two_hold_is_made_of_their_two_steps_every_hold_of_either_is_a_hold_of_what_they_hold_and_with_change_over_one_turn_is_shared
import Definitions.Def_APFBuilder_TwoOccupantsWithAnyNumberOfRingsAndHoldsOfTheFirstThatAreHoldsOfWhatTheTwoHold
import Definitions.Def_APFBuilder_AStepOfWhatTwoHoldThatIsMadeOfTheirTwoStepsAndNothingElse

set_option autoImplicit false

namespace APFBuilder.EveryHoldOfEither

open APFSib.NothingMoreThanPairs APFSib.WaysToHoldTogether APFBuilder.HoldsOfOne APFBuilder.OwnStepOfTheTwo

variable {I : Type*} [DecidableEq I]

theorem tf (X : Joint) (b : Fin 2) : turnFirst X 0 b = -X 1 b ∧ turnFirst X 1 b = X 0 b := ⟨rfl, rfl⟩

theorem ts (X : Joint) (a : Fin 2) : turnSecond X a 0 = -X a 1 ∧ turnSecond X a 1 = X a 0 := ⟨rfl, rfl⟩

theorem e00_is : e00 0 0 = 1 ∧ e00 0 1 = 0 ∧ e00 1 0 = 0 ∧ e00 1 1 = 0 := ⟨rfl, rfl, rfl, rfl⟩

omit [DecidableEq I] in
theorem steps (A : Blocks I) : firstStep (firstStep A) = -A ∧ secondStep (secondStep A) = -A ∧
    firstStep (secondStep A) = secondStep (firstStep A) ∧ changed (firstStep A) = secondStep (changed A) ∧
    changed (secondStep A) = firstStep (changed A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact twice (A i j)
  · funext i j a b; fin_cases b <;> simp [secondStep, second, turnSecond]
  · funext i j a b; fin_cases a <;> fin_cases b <;> simp [firstStep, secondStep, first, second, turnFirst, turnSecond]
  · funext i j a b; fin_cases b <;> rfl
  · funext i j a b; fin_cases a <;> rfl

theorem over_first_over (X : Joint) : over (turnFirst (over X)) = turnSecond X := by
  funext a b; fin_cases b <;> simp [over, turnFirst, turnSecond]

theorem stays_on_its_block {T : Blocks I →+ Blocks I} (h : GoesWithBoth T) (k l : I) (X : Joint) :
    T (put k l X) = put k l (T (put k l X) k l) := by
  have r : rowOver k (T (put k l X)) = -T (put k l X) := by
    rw [rowOver, ← h.ring1, ← h.ring1, ← map_neg]; congr 1; funext i j
    show rowOver k _ i j = _
    rw [rowOver_eq]; by_cases e : i = k <;> simp [put, e]
  have c : colOver l (T (put k l X)) = -T (put k l X) := by
    have t : ∀ A, T (colOver l A) = colOver l (T A) := by
      intro A
      have s : ∀ B : Blocks I, colOver l B = across (knockRing l (across (across (knockRing l (across B))))) := fun _ => rfl
      rw [s, s, h.ring2, h.ring2]
    rw [← t, ← map_neg]; congr 1; funext i j
    rw [colOver_eq]; by_cases e : j = l <;> simp [put, e]
  have half : ∀ Y : Joint, Y = -Y → Y = 0 := by
    intro Y e; funext a b
    have := congrFun (congrFun e a) b
    simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢; omega
  funext i j
  by_cases e : i = k
  · by_cases e' : j = l
    · subst e; subst e'; simp [put]
    · have := congrFun (congrFun c i) j
      rw [colOver_eq, if_neg e'] at this
      simpa [put, e'] using half _ this
  · have := congrFun (congrFun r i) j
    rw [rowOver_eq, if_neg e] at this
    simpa [put, e] using half _ this

theorem alike_on_every_block {T : Blocks I →+ Blocks I} (h : GoesWithBoth T) (o k l : I) (X : Joint) :
    T (put k l X) k l = T (put o o X) o o := by
  have one : ∀ k l, T (put k l X) k l = T (put o l X) o l := by
    intro k l
    by_cases e : k = o
    · rw [e]
    · have m : put k l X = headTurn o k (put o l X) := by
        funext a b
        by_cases x : a = o
        · subst x; simp [put, headTurn, e, Ne.symm e]
        · by_cases y : a = k
          · subst y; simp [put, headTurn, x]
          · simp [put, headTurn, x, y]
      rw [m, h.head1 o k (Ne.symm e)]; simp [headTurn, e]
  rw [one k l]
  by_cases e : l = o
  · rw [e]
  · have m : put o l X = across (headTurn o l (across (put o o X))) := by
      funext a b
      by_cases x : b = o
      · subst x
        by_cases y : a = b <;> simp [put, across, headTurn, e, Ne.symm e, y, over_nought]
      · by_cases y : b = l
        · subst y; by_cases z : a = o <;> simp [put, across, headTurn, x, z, over_over, over_nought]
        · simp [put, across, headTurn, x, y, over_nought]
    rw [m, h.head2 o l (Ne.symm e)]
    simp [across, headTurn, e, over_over]

/-- **Every hold of either goes with the step exactly when the step is made of their two.** So the thing that the proof
rests on is the whole content of the author's sentence on the raw joint. It is no more than the sentence, and no less. -/
theorem every_hold_of_either_goes_with_it_iff [Fintype I] (T : Blocks I →+ Blocks I) :
    GoesWithBoth T ↔ ∃ p q r s : ℤ, ∀ A, T A = p • A + q • first A + r • second A + s • first (second A) := by
  constructor
  · intro h
    by_cases em : IsEmpty I
    · exact ⟨0, 0, 0, 0, fun A => by funext i; exact em.elim i⟩
    obtain ⟨o⟩ := not_isEmpty_iff.mp em
    let t : Joint → Joint := fun X => T (put o o X) o o
    have pa : ∀ X Y : Joint, put o o (X + Y) = put o o X + put o o Y := by
      intro X Y; funext a b; by_cases e : a = o ∧ b = o <;> simp [put, e]
    have pz : ∀ (n : ℤ) (X : Joint), put o o (n • X) = n • put o o X := by
      intro n X; funext a b; by_cases e : a = o ∧ b = o <;> simp [put, e]
    have ta : ∀ X Y, t (X + Y) = t X + t Y := by intro X Y; simp only [t, pa, map_add]; rfl
    have tz : ∀ (n : ℤ) X, t (n • X) = n • t X := by intro n X; simp only [t, pz, map_zsmul]; rfl
    have t1 : ∀ X, t (turnFirst X) = turnFirst (t X) := by
      intro X
      have m : put o o (turnFirst X) = knockRing o (put o o X) := by
        funext a b; by_cases x : a = o <;> by_cases y : b = o <;> simp [put, knockRing, x, y, turn_nought]
      simp only [t, m, h.ring1]; simp [knockRing]
    have t2 : ∀ X, t (turnSecond X) = turnSecond (t X) := by
      intro X
      have m : put o o (turnSecond X) = across (knockRing o (across (put o o X))) := by
        funext a b
        by_cases x : a = o <;> by_cases y : b = o <;>
          simp [put, across, knockRing, x, y, over_first_over, over_nought, turn_nought]
      simp only [t, m, h.ring2]; simp [across, knockRing, over_first_over]
    have base : ∀ X : Joint, X = X 0 0 • e00 + X 1 0 • turnFirst e00 + X 0 1 • turnSecond e00 + X 1 1 • turnFirst (turnSecond e00) := by
      intro X; funext a b; fin_cases a <;> fin_cases b <;> simp [tf, ts, e00_is]
    refine ⟨t e00 0 0, t e00 1 0, t e00 0 1, t e00 1 1, fun A => ?_⟩
    have one : ∀ X, t X = t e00 0 0 • X + t e00 1 0 • turnFirst X + t e00 0 1 • turnSecond X + t e00 1 1 • turnFirst (turnSecond X) := by
      intro X
      conv_lhs => rw [base X]
      rw [ta, ta, ta, tz, tz, tz, tz, t1, t2, t1, t2]
      generalize t e00 = Y
      funext a b; fin_cases a <;> fin_cases b <;> simp [tf, ts] <;> ring
    have s : ∀ B : Blocks I, B = ∑ i, ∑ j, put i j (B i j) := by
      intro B; funext a b
      simp only [Finset.sum_apply, put]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b] <;> simp +contextual [eq_comm]
    have block : ∀ k l, T A k l = t (A k l) := by
      intro k l
      conv_lhs => rw [s A]
      simp only [map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single k, Finset.sum_eq_single l]
      · exact alike_on_every_block h o k l _
      · intro j _ e; rw [stays_on_its_block h]; simp [put, Ne.symm e]
      · simp
      · intro i _ e; refine Finset.sum_eq_zero fun j _ => ?_; rw [stays_on_its_block h]; simp [put, Ne.symm e]
      · simp
    funext k l
    rw [block, one]; rfl
  · rintro ⟨p, q, r, s, m⟩
    refine ⟨fun k A => ?_, fun j k e A => ?_, fun k A => ?_, fun j k e A => ?_⟩ <;> rw [m, m] <;> funext i l a b
    · by_cases x : i = k <;> fin_cases a <;> fin_cases b <;> simp [knockRing, first, second, turnFirst, turnSecond, x] <;> ring
    · by_cases x : i = j <;> by_cases y : i = k <;> fin_cases a <;> fin_cases b <;>
        simp [headTurn, first, second, turnFirst, turnSecond, x, y, Ne.symm e] <;> ring
    · by_cases x : l = k <;> fin_cases a <;> fin_cases b <;>
        simp [knockRing, across, over, first, second, turnFirst, turnSecond, x] <;> ring
    · by_cases x : l = j <;> by_cases y : l = k <;> fin_cases a <;> fin_cases b <;>
        simp [headTurn, across, over, first, second, turnFirst, turnSecond, x, y, Ne.symm e] <;> ring

section

variable {W : Type*} [AddCommGroup W] {K : W →+ W} {J : Blocks I →+ W}

omit [DecidableEq I] in
/-- **P10's second sentence on held rings, any number each,** from the two that name no way round. -/
theorem a_turn_of_either (free : Free W) (twice : ∀ w, K (K w) = -w) (made : MadeOfTheirSteps firstStep secondStep J K)
    (over : IsHoldOf K J across) (A : Blocks I) : J (first A) = J (second A) := by
  obtain ⟨P, hP, p⟩ := over
  exact a_turn_of_either_is_the_same free twice (fun x => (steps x).2.2.1) (fun x => (steps x).1) (fun x => (steps x).2.1) made
    ⟨changed, fun x => (steps x).2.2.2.1, fun x => (steps x).2.2.2.2, fun x => ⟨across x, rfl⟩, P, hP, p⟩ A

end

omit [DecidableEq I] in
/-- The product's step is made of their two. -/
theorem the_products_step_is_made_of_their_steps : MadeOfTheirSteps firstStep secondStep (products (I := I)) allRings :=
  record_248_gives_it fun A => by funext i j; exact product_first (A i j)

omit [DecidableEq I] in
/-- **The mirror's step is made of their two,** so the sentence holds of it; changing the two over is what it fails. -/
theorem the_mirror_is_made_of_their_steps : MadeOfTheirSteps firstStep secondStep (mirrors (I := I)) allRings ∧
    ¬ IsHoldOf allRings (mirrors (I := Fin 1)) across := by
  have t : ∀ X : Joint, theMirror (turnFirst X) = ring (theMirror X) := by
    intro X; ext <;> (simp [theMirror, turnFirst, ring]; try ring)
  have m : MadeOfTheirSteps firstStep secondStep (mirrors (I := Fin 1)) allRings :=
    record_248_gives_it fun A => by funext i j; exact t (A i j)
  refine ⟨record_248_gives_it fun A => by funext i j; exact t (A i j), fun o => ?_⟩
  have free : Free (Fin 1 → Fin 1 → ℤ × ℤ) := fun n w hn e => by
    funext i j; exact ring_turns_over.2 n (w i j) hn (congrFun (congrFun e i) j)
  have q := a_turn_of_either free (fun w => by funext i j; exact ring_turns_over.1 (w i j)) m o (fun _ _ => joint (0, 0))
  exact absurd q (by decide)

/-- **In Auditor 297's reading the step is not made of their two,** though it holds no more than pairs, and changing the
two over is a hold of it. Its step is one of its own. -/
theorem in_her_control_the_step_is_its_own : ¬ MadeOfTheirSteps firstStep secondStep M APFAuditor.Four297.K4 := by
  intro m
  obtain ⟨-, o, -, -, A, hA⟩ := in_her_control_only_the_heading_turn_fails
  exact hA (a_turn_of_either APFAuditor.Four297.base.2 APFAuditor.Four297.base.1 m o A)

/-- **The same for the knock of the whole raw joint of two rings each.** -/
theorem the_raw_knock_is_its_own : ¬ MadeOfTheirSteps firstStep secondStep (AddMonoidHom.id (Blocks (Fin 2))) rawKnock := by
  intro m
  obtain ⟨t, -, o, -, A, hA⟩ := fixed_by_what_they_hold_is_not_enough
  refine hA (a_turn_of_either (fun n w hn e => ?_) t m o A)
  funext i j a b
  have := congrFun (congrFun (congrFun (congrFun e i) j) a) b
  simpa [hn] using this

end APFBuilder.EveryHoldOfEither

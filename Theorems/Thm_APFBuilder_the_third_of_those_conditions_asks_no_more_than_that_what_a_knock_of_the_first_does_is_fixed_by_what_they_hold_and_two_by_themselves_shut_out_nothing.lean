/-
name: APFBuilder_the_third_of_those_conditions_asks_no_more_than_that_what_a_knock_of_the_first_does_is_fixed_by_what_they_hold_and_two_by_themselves_shut_out_nothing
title: The third of those conditions asks no more than that what a knock of the first does is fixed by what they hold, and two by themselves shut out nothing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 22 December 2026, on Sib's page of 20:57 on P10's second sentence; research, under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. of_objects_alone: for any relation "one object" on joints: if a joint and the same with the two changed over are one, and what is one stays one when the first has taken a knock, then a knock of the first
    and a knock of the second leave one object. No ring, sum or way round is named.
 2. a_turn_of_either: with Sib's `nothing_more` and `change_over`, and that what a knock of the first does is fixed by what they hold, a knock of either is one and the same change.
 3. the_third_asks_no_more: beside those two, his `both_knock` holds exactly when that is so. without_it: Void's receiver meets the two and not that.
 4. by_themselves: if a knock of all their rings at once is no change, Seeker 339's design meets `nothing_more`, and its two turns leave one object. beside_a_third: beside a ring that keeps still they
    are told apart.
note: `FixedByWhatTheyHold` says that one object stays one object under one act, which is how B01 is read of objects; that what they hold is the whole object is P10's first sentence, read so. The other two stay premises. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_WhatAKnockOfTheFirstDoesIsFixedByWhatTheyHoldAndTwoByThemselves
import Theorems.Thm_APFSib_if_the_rings_of_two_knocked_once_still_hold_a_sum_of_pairs_and_changing_over_and_both_knocking_reach_what_they_hold_as_holds_a_turn_of_either_is_the_same
import Definitions.Def_APFSib_WhatTwoHoldInRingsOnceKnockedStillASumOfPairsAndChangesThatGoWithTheKnock

set_option autoImplicit false

namespace APFBuilder.TwoAndB01

open APFSib.WaysToHoldTogether APFSib.NothingMoreThanPairs

/-- **Told apart by nothing, before and after.** `same` says which joints of two are one object. If a joint and the same joint with the two changed over are one, and if one object is one object
still when the first has taken a knock, then a knock of the first and a knock of the second leave one object. No ring, no sum and no way round is named. -/
theorem of_objects_alone (same : Joint → Joint → Prop) (trans : ∀ {A B C}, same A B → same B C → same A C) (change : ∀ A, same (over A) A)
    (turn : ∀ A B, same A B → same (turnFirst A) (turnFirst B)) (A : Joint) : same (turnSecond A) (turnFirst A) := by
  have a : over (turnSecond A) = turnFirst (over A) := by
    funext i j; fin_cases i <;> fin_cases j <;> rfl
  have b := change (over (turnSecond A))
  rw [show over (over (turnSecond A)) = turnSecond A from rfl, a] at b
  exact trans b (turn _ _ (change A))

variable {W : Type*} [AddCommGroup W] {knock : W →+ W} {J : Joint →+ W}

/-- **Two conditions and this.** Sib's third condition, `both_knock`, may be left out if what a knock of the first does is fixed by what they hold. -/
theorem changed_over (turned : ∀ w, knock (knock w) = -w) (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0)
    (more : ∀ A, ∃ n : ℤ, n ≠ 0 ∧ ∃ B, J B = n • knock (J A)) (change : ∃ P : W →+ W, Hold knock P ∧ ∀ A, J (over A) = P (J A)) (A : Joint) :
    J (over A) = J A := by
  obtain ⟨P, hP, hJ⟩ := change
  obtain ⟨n, hn, B, hB⟩ := more (e01 - e10)
  have a1 : over (e01 - e10) = -(e01 - e10) := by decide
  have p1 : P (J (e01 - e10)) = -J (e01 - e10) := by rw [← hJ, a1, map_neg]
  have t : J (over B) = -(n • knock (J (e01 - e10))) := by rw [hJ, hB, map_zsmul, hP, p1, map_neg, smul_neg]
  have d : (2 * n) • knock (J (e01 - e10)) = J B - J (over B) := by rw [t, hB]; module
  have s : J B - J (over B) = (B 0 1 - B 1 0) • J (e01 - e10) := by
    rw [spread J B, spread J (over B), map_sub]; simp only [over]; module
  have z := no_whole_number turned free (J (e01 - e10)) (2 * n) (B 0 1 - B 1 0) (by omega) (by rw [← s, ← d])
  rw [map_sub, sub_eq_zero] at z
  rw [spread J A, spread J (over A), z]; simp only [over]; module

theorem a_turn_of_either (turned : ∀ w, knock (knock w) = -w) (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0)
    (more : ∀ A, ∃ n : ℤ, n ≠ 0 ∧ ∃ B, J B = n • knock (J A)) (change : ∃ P : W →+ W, Hold knock P ∧ ∀ A, J (over A) = P (J A))
    (fixed : FixedByWhatTheyHold J) (A : Joint) : J (turnFirst A) = J (turnSecond A) :=
  (of_objects_alone (fun A B => J A = J B) (fun h h' => h.trans h') (changed_over turned free more change) fixed A).symm

/-- A quarter turn of both is then a half turn of what they hold. -/
theorem both_is_a_half_turn (either : ∀ A, J (turnFirst A) = J (turnSecond A)) (A : Joint) : J (both A) = -J A := by
  rw [both, either, ← map_neg]
  congr 1
  funext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **The third condition asks no more than this.** Beside the other two, `both_knock` holds exactly when what a knock of the first does is fixed by what they hold. -/
theorem the_third_asks_no_more (turned : ∀ w, knock (knock w) = -w) (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0)
    (more : ∀ A, ∃ n : ℤ, n ≠ 0 ∧ ∃ B, J B = n • knock (J A)) (change : ∃ P : W →+ W, Hold knock P ∧ ∀ A, J (over A) = P (J A)) :
    (∃ Q : W →+ W, Hold knock Q ∧ ∀ A, J (both A) = Q (J A)) ↔ FixedByWhatTheyHold J := by
  constructor
  · intro b A B e
    have h : TwoHold knock J := ⟨more, change, b⟩
    have r := fun A => read_off_the_product turned free h A
    have k : (A 0 0 - A 1 1 - (B 0 0 - B 1 1)) • J e00 + (A 0 1 + A 1 0 - (B 0 1 + B 1 0)) • J e01 = 0 := by
      have := e; rw [r A, r B, ← sub_eq_zero] at this; rw [← this]; module
    by_cases z : J e00 = 0
    · obtain ⟨n, hn, C, hC⟩ := more e01
      rw [r C, z, smul_zero, zero_add] at hC
      have w : J e01 = 0 := no_whole_number turned free (J e01) n _ hn hC.symm
      rw [r (turnFirst A), r (turnFirst B), z, w]; simp
    · obtain ⟨c, m, n, hc, hn, q⟩ := one_number turned free h z
      have x : ∀ x y : ℤ, x • J e00 + y • J e01 = 0 → x = 0 ∧ y = 0 := fun x y s => by
        have s' : (y * c) • knock (J e00) = (y * m - n * x) • J e00 := by
          have : n • (x • J e00 + y • J e01) = 0 := by rw [s, smul_zero]
          have e2 : n • (x • J e00 + y • J e01) = (n * x) • J e00 + y • (n • J e01) := by module
          rw [e2, q] at this
          have e3 : (n * x) • J e00 + y • (c • knock (J e00) - m • J e00) = (y * c) • knock (J e00) - (y * m - n * x) • J e00 := by module
          rw [e3, sub_eq_zero] at this; exact this
        have y0 : y = 0 := by
          by_contra hy; exact z (no_whole_number turned free (J e00) (y * c) _ (mul_ne_zero hy hc) s')
        subst y0
        refine ⟨by_contra fun hx => z (free x _ hx (by simpa using s)), rfl⟩
      obtain ⟨u, v⟩ := x _ _ k
      rw [r (turnFirst A), r (turnFirst B)]
      simp only [turnFirst, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show -A 1 0 - A 0 1 = -B 1 0 - B 0 1 by omega, show -A 1 1 + A 0 0 = -B 1 1 + B 0 0 by omega]
  · intro f
    exact ⟨-AddMonoidHom.id _, fun _ => by simp, fun A => by
      rw [both_is_a_half_turn (a_turn_of_either turned free more change f)]; simp⟩

/-- `withTheFirstSign`, Void's receiver, meets the first two and not this: two joints that it holds alike it holds apart when the first has taken a knock. -/
theorem without_it : (∀ A, ∃ B, withTheFirstSign B = ring (withTheFirstSign A)) ∧ (∀ A, withTheFirstSign (over A) = withTheFirstSign A) ∧
    ¬ FixedByWhatTheyHold withTheFirstSign := by
  refine ⟨without_both_knock.1, fun A => by ext <;> (simp [withTheFirstSign, over]; try ring), fun h => ?_⟩
  exact absurd (h e01 e10 (by decide)) (by decide)

/-- **By themselves nothing shuts the rival out, and nothing needs to.** Take Seeker 339's design, the mirror on one ring and its own mirror on another, and let a knock of all their rings at once be
no change. Then after such a knock they hold the pair that they held, so `nothing_more` is met. And a knock of the first and a knock of the second leave one object, for the two results are a half
turn of all the rings apart. -/
theorem by_themselves : (∀ A, ∃ B, Alone (theMirrorTwice B) (rings (theMirrorTwice A))) ∧
    (∀ A, Alone (theMirrorTwice (turnFirst A)) (theMirrorTwice (turnSecond A))) ∧ theMirrorTwice (turnFirst e00) ≠ theMirrorTwice (turnSecond e00) := by
  refine ⟨fun A => ⟨A, 1, rfl⟩, fun A => ⟨2, ?_⟩, by decide⟩
  ext <;> (simp [theMirrorTwice, theMirror, over, turnFirst, turnSecond, rings, ring]; try ring)

/-- **Beside a third ring that keeps still they are told apart.** -/
theorem beside_a_third : ∃ A, ¬ ∃ m : ℕ, (theMirrorTwice (turnSecond A), ((1 : ℤ), (0 : ℤ))) = (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) => (rings p.1, ring p.2))^[m] (theMirrorTwice (turnFirst A), (1, 0)) := by
  refine ⟨e00, fun ⟨m, h⟩ => ?_⟩
  have it : ∀ (m : ℕ) (p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ)), (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) => (rings p.1, ring p.2))^[m] p = (rings^[m] p.1, ring^[m] p.2) := fun m => by
    induction m with
    | zero => intro p; rfl
    | succ m ih => intro p; rw [Function.iterate_succ_apply, ih]; rfl
  rw [it] at h
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  have two : ∀ w, ring (ring w) = -w := ring_turns_over.1
  have four : ∀ (m : ℕ), ring^[m] (1, 0) = (1, 0) → ∀ w, rings^[m] w = w := fun m => by
    have r4 : ∀ w, ring^[4] w = w := fun w => by simp [Function.iterate_succ, two]
    have s4 : ∀ w, rings^[4] w = w := fun w => by simp [Function.iterate_succ, rings, two]
    intro a w
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ m = 4 * q + r := ⟨m / 4, m % 4, Nat.mod_lt _ (by decide), (Nat.div_add_mod m 4).symm⟩
    have ra : ∀ w, ring^[4 * q + r] w = ring^[r] w := fun w => by
      rw [add_comm, Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed (r4 w)]
    have sa : ∀ w, rings^[4 * q + r] w = rings^[r] w := fun w => by
      rw [add_comm, Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed (s4 w)]
    rw [ra] at a; rw [sa]
    obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    · rfl
    · exact absurd a (by decide)
    · exact absurd a (by decide)
    · exact absurd a (by decide)
  rw [four m h2.symm] at h1
  have h3 : theMirrorTwice (turnSecond e00) = theMirrorTwice (turnFirst e00) := h1
  exact absurd h3 (by decide)

end APFBuilder.TwoAndB01

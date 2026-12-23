/-
name: APFSib_if_two_occupants_may_be_put_in_each_others_place_and_what_they_hold_is_fixed_by_their_two_numbers_a_turn_of_either_is_the_same_turn_of_it
title: If two occupants may be put in each other's place, and what they hold is fixed by their two numbers, a turn of either is the same turn of it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Two liars that nothing tells apart are one liar, and cannot both go against the other.
 2. If two may be put in each other's place, and what they hold is fixed by their numbers up to ring names and a turn of
    the whole, then given each other's numbers they hold the same.
 3. Then, on any number of rings, a turn of the one is the same turn of what they hold as a turn of the other.
 4. Controls: without either condition the opposite rule stands. pairOf passes.
note: Its reading as "from the installed sentences alone" is withdrawn (Auditor 255; MSG Sib 650): record 200 does not say that one may be put in the other's place. The theorem stands on its named conditions. One letter differs from the research file: a map or a type named by a single capital there is V here, for the gate's rule. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AnEncounterOfTwoOccupantsTheSameUpToRingNamesAndATurnAndNothingMore
import Theorems.Thm_APFSib_which_joined_first_is_no_fact_says_as_much_as_the_product_and_under_the_opposite_rule_the_first_shows
import Definitions.Def_APFSib_ThreeAtOnePlaceTheLastTwoJoinedFirstAndWhatTwoHoldAsHeldRings

set_option autoImplicit false

namespace APFSib.TwoLiars

open APFSib.Liar APFSib.Joining

/-- **1. Two liars who are the same are one liar.** If each goes against the other, and nothing tells them apart, each goes
against itself. -/
theorem two_same_liars_are_the_liar {V : Type*} (goes : V → Bool) (a b : V) (opposite : goes a = !goes b)
    (same : goes a = goes b) : goes a = !goes a := by rw [← same] at opposite; exact opposite

theorem no_two_same_liars {V : Type*} (goes : V → Bool) (a b : V) (opposite : goes a = !goes b)
    (same : goes a = goes b) : False := by
  have := two_same_liars_are_the_liar goes a b opposite same
  cases h : goes a <;> simp [h] at this

section Encounter

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- **2. Give the two each other's numbers, and they hold the same.** -/
theorem the_same_with_the_numbers_changed_over (H : Encounter V n) (e : Either H) (s : SameInEvery H)
    (m : NothingMore H) (A B : V) (z w : GaussianInt) (x y : Fin n → GaussianInt)
    (h : H A z B w x) (h' : H A w B z y) : SameHeld x y := by
  have h1 := s (Equiv.swap A B) A z B w x h
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at h1
  exact m A w B z x y (e B z A w x h1) h'

end Encounter

theorem powers_of_p (j : ℕ) :
    ((p ^ (j + 1)).re % 5 = 2 ∧ (p ^ (j + 1)).im % 5 = 1) ∨ ((p ^ (j + 1)).re % 5 = 3 ∧ (p ^ (j + 1)).im % 5 = 4) := by
  induction j with
  | zero => left; simp [p]
  | succ j ih =>
    have hr : (p ^ (j + 1 + 1)).re = 2 * (p ^ (j + 1)).re - (p ^ (j + 1)).im := by
      rw [pow_succ, Zsqrtd.re_mul]; simp [p]; ring
    have him : (p ^ (j + 1 + 1)).im = (p ^ (j + 1)).re + 2 * (p ^ (j + 1)).im := by
      rw [pow_succ, Zsqrtd.im_mul]; simp [p]; ring
    rw [hr, him]; omega

theorem mirror_is_not_undone {n : ℕ} (c : Fin n → GaussianInt) (π : Equiv.Perm (Fin n)) (u : GaussianInt)
    (hu : u ^ 4 = 1) (h : ∀ k, p * c k = u * (star p * c (π k))) (k : Fin n) : c k = 0 := by
  have step : ∀ (j : ℕ) (k : Fin n), p ^ j * c k = u ^ j * ((star p) ^ j * c ((π ^ j) k)) := by
    intro j
    induction j with
    | zero => intro k; simp
    | succ j ih =>
      intro k
      calc p ^ (j + 1) * c k = p * (p ^ j * c k) := by ring
        _ = u ^ j * ((star p) ^ j * (p * c ((π ^ j) k))) := by rw [ih k]; ring
        _ = u ^ (j + 1) * ((star p) ^ (j + 1) * c (π ((π ^ j) k))) := by rw [h]; ring
        _ = _ := by rw [pow_succ' π j, Equiv.Perm.mul_apply]
  have pos : 0 < orderOf π := orderOf_pos π
  have e := step (4 * orderOf π) k
  rw [pow_mul u, hu, one_pow, one_mul, mul_comm 4 (orderOf π), pow_mul π, pow_orderOf_eq_one, one_pow,
    Equiv.Perm.one_apply, ← star_pow] at e
  by_contra ck
  have e' : p ^ (orderOf π * 4) = star (p ^ (orderOf π * 4)) := mul_right_cancel₀ ck e
  have im0 : (p ^ (orderOf π * 4)).im = 0 := by
    have h1 := congrArg Zsqrtd.im e'
    rw [Zsqrtd.im_star] at h1; omega
  obtain ⟨j, hj⟩ : ∃ j, orderOf π * 4 = j + 1 := ⟨orderOf π * 4 - 1, by omega⟩
  rw [hj] at im0
  rcases powers_of_p j with ⟨_, b⟩ | ⟨_, b⟩ <;> rw [im0] at b <;> norm_num at b

/-- **3. If what two hold is the same with the numbers changed over, the two are alike.** On any number of rings, up to
their names and a turn of the whole, which may be chosen afresh for each two numbers. -/
theorem the_same_either_way_makes_them_alike {n : ℕ} (B : GaussianInt →+ GaussianInt →+ (Fin n → GaussianInt))
    (t : TurnsHeldRings B) (s : ∀ z w, SameHeld (B z w) (B w z)) (z w : GaussianInt) :
    B (i * z) w = B z (i * w) := by
  rcases t with ⟨h1 | h1, h2 | h2⟩
  · funext k; rw [h1, h2]
  · have f : ∀ z w k, B z w k = z * star w * B 1 1 k := fun z w k => by
      rw [show B z w k = z * B 1 w k from
          forward_is_multiple ((ring B k).flip w) (fun z => h1 z w k) z,
        show B 1 w k = star w * B 1 1 k from
          backward_is_mirrored_multiple (ring B k 1) (fun w => h2 1 w k) w]; ring
    have c0 : ∀ k, B 1 1 k = 0 := by
      obtain ⟨π, u, hu, h⟩ := s 1 p
      refine mirror_is_not_undone (fun k => B 1 1 k) π u hu fun k => ?_
      have := h k
      rw [f p 1 k, f 1 p (π k)] at this
      simpa using this
    funext k; rw [f, f z, c0]; ring
  · have f : ∀ z w k, B z w k = star z * w * B 1 1 k := fun z w k => by
      rw [show B z w k = star z * B 1 w k from
          backward_is_mirrored_multiple ((ring B k).flip w) (fun z => h1 z w k) z,
        show B 1 w k = w * B 1 1 k from
          forward_is_multiple (ring B k 1) (fun w => h2 1 w k) w]; ring
    have c0 : ∀ k, B 1 1 k = 0 := by
      obtain ⟨π, u, hu, h⟩ := s p 1
      refine mirror_is_not_undone (fun k => B 1 1 k) π u hu fun k => ?_
      have := h k
      rw [f 1 p k, f p 1 (π k)] at this
      simpa using this
    funext k; rw [f, f z, c0]; ring
  · funext k; rw [h1, h2]

/-- **4. The last four words of P10 follow from the rest.** Two occupants, the same in every occupant, at one place, who hold
pairs of their two numbers and nothing more, a turn of either being a turn of what they hold: the two turns are the
same way round. -/
theorem the_same_way_round {V : Type*} [DecidableEq V] {n : ℕ} (H : Encounter V n) (e : Either H)
    (s : SameInEvery H) (m : NothingMore H) (A A' : V)
    (B : GaussianInt →+ GaussianInt →+ (Fin n → GaussianInt)) (t : TurnsHeldRings B)
    (holds : ∀ z w, H A z A' w (B z w)) (z w : GaussianInt) : B (i * z) w = B z (i * w) :=
  the_same_either_way_makes_them_alike B t
    (fun z w => the_same_with_the_numbers_changed_over H e s m A A' z w _ _ (holds z w) (holds w z)) z w

/-- **5. The opposite rule holds something more: which of the two is first.** It is no function of the two numbers. -/
theorem the_opposite_rule_is_not_of_the_two_numbers :
    ¬ ∃ F : Sym2 GaussianInt → GaussianInt, ∀ z w, F s(z, w) = forthBack z w := by
  rintro ⟨F, h⟩
  have := (h 1 i).symm.trans ((congrArg F Sym2.eq_swap).trans (h i 1))
  have := congrArg Zsqrtd.im this
  simp [forthBack_apply, i] at this

theorem the_product_is_of_the_two_numbers : ∃ F : Sym2 GaussianInt → GaussianInt, ∀ z w, F s(z, w) = z * w :=
  ⟨Sym2.lift ⟨fun z w => z * w, fun z w => mul_comm z w⟩, fun _ _ => rfl⟩

/-- **6. Drop "the same in every occupant", and opposite stands.** One occupant always goes forward, the other back. -/
theorem without_the_same : ∃ H : Encounter Bool 1, Either H ∧ NothingMore H ∧ ¬ SameInEvery H ∧
    ∀ z w, H true z false w (one (forthBack z w)) := by
  refine ⟨fun A z B w x => A ≠ B ∧ x = one (if A then z * star w else star z * w), ?_, ?_, ?_, ?_⟩
  · rintro A z B w x ⟨h, rfl⟩
    refine ⟨h.symm, ?_⟩
    cases A <;> cases B <;> simp_all [mul_comm]
  · rintro A z B w x y ⟨_, rfl⟩ ⟨_, rfl⟩
    exact ⟨1, 1, by simp, fun k => by simp⟩
  · intro s
    have := (s (Equiv.swap true false) true 1 false i _ ⟨by simp, rfl⟩).2
    have := congrArg Zsqrtd.im (congrFun this 0)
    simp [one, i] at this
  · intro z w; exact ⟨by simp, by simp [forthBack_apply]⟩

/-- **7. Drop "nothing more", and opposite stands.** Either may be first, and what they hold tells which. -/
theorem without_nothing_more : ∃ H : Encounter Bool 1, Either H ∧ SameInEvery H ∧ ¬ NothingMore H ∧
    ∀ z w, H true z false w (one (forthBack z w)) := by
  refine ⟨fun _ z _ w x => x = one (z * star w) ∨ x = one (star z * w), ?_, ?_, ?_, ?_⟩
  · rintro _ z _ w x (rfl | rfl)
    · right; rw [mul_comm]
    · left; rw [mul_comm]
  · intro _ _ _ _ _ _ h; exact h
  · intro m
    obtain ⟨π, u, hu, h⟩ := m true 1 false p _ _ (Or.inl rfl) (Or.inr rfl)
    have h0 := h 0
    simp only [one, star_one, one_mul] at h0
    exact one_ne_zero (mirror_is_not_undone (fun _ : Fin 1 => (1 : GaussianInt)) 1 u hu
      (fun _ => by simpa using h0) 0)
  · intro z w; left; rfl

open APFPaper6.TurnRule3 APFPaper6.TwoWays in
/-- **8. The pairing on file passes.** Change the two over, and `pairOf` holds the same four numbers, with two of the
names of its rings changed over. -/
theorem the_pairing_on_file_is_the_same_either_way (a b : Num4) :
    onHeading (pairOf b a).1 = onHeading (pairOf a b).1 ∧
    againstHeading (pairOf b a).1 = onHeading (pairOf a b).2 ∧
    onHeading (pairOf b a).2 = againstHeading (pairOf a b).1 ∧
    againstHeading (pairOf b a).2 = againstHeading (pairOf a b).2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [onHeading, againstHeading, pairOf, cmul] <;> ring

end APFSib.TwoLiars

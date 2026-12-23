/-
name: APFSib_either_what_two_hold_ring_by_ring_is_the_product_of_their_numbers_but_for_one_count_or_an_exchange_of_two_rings_of_one_at_one_way_shows_in_it_and_never_both
title: Either what two hold, ring by ring, is the product of their numbers but for one count, or an exchange of two rings of one at one way shows in it, and never both
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, nothing tells which (Closet sib/Research/Nothing_tells_which_2026-12-23), on the author's words to him of 12:15, 23 December 2026, "We know the answer based on our previous physics and Feynman
 analysis?"; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 How many rings stand between each ring of the one and each of the other is any table. The states of two rings of one of them, at one way, are exchanged; the other and the wiring are left as they are.
 1. its_own_number_never_shows_it: that one's own number is the same.
 2. nothing_tells_exactly_when_one_count, either_it_is_the_pair_or_it_tells_which: no such exchange shows in what the two hold exactly when there is one count for all pairs; and exactly one of the two cases is so.
 3. each_with_each_once: with something held and the fewest rings, there is one ring for each pair, all alike at the start.
 4. the_diagonal_tells: the Auditor's table of 298, with a pair missing and a pair twice, tells.
note: Taken as given: rings side by side add, and a ring between the two goes one quarter on with a step of either. That nothing tells is a premise. Sib's reading for it, that a way "that keeps no record" speaks of what the two hold too, has
 not been classed. It does not say which of the two stepped. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TwoRingsOfOneOfTheTwoExchangedWithTheOtherAndTheWiringLeftAsTheyAre
import Theorems.Thm_APFSib_if_what_is_read_of_two_is_fixed_by_the_number_that_each_holds_every_ring_of_the_one_has_as_many_rings_with_every_ring_of_the_other_and_with_the_fewest_it_is_one
import Definitions.Def_APFSib_AnyCountOfRingsBetweenEachRingOfTheOneAndEachOfTheOther

set_option autoImplicit false

namespace APFSib.NothingTellsWhich

open APFSib.Proposition APFSib.EachWithEach

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

variable {W : Fin 2 → Type} [∀ t, DecidableEq (W t)]

theorem but_exchanged {C : Type} [DecidableEq C] (c d : C) : but c ∘ Equiv.swap c d = but d := by
  funext r
  simp only [Function.comp, but]
  by_cases h : r = d
  · subst h; simp
  · by_cases k : r = c
    · subst k; simp [h, Ne.symm h]
    · rw [Equiv.swap_apply_of_ne_of_ne k h]; simp [h, k]

/-- An exchange never shows in the one's own number. -/
theorem its_own_number_never_shows_it {C X : Type} [Fintype C] [DecidableEq C] [DecidableEq X] (u : C → X) (x : C → Bool × Bool) (c d : C)
    (e : u c = u d) : alone u (x ∘ Equiv.swap c d) = alone u x := by
  funext i
  unfold alone
  refine Fintype.sum_equiv (Equiv.swap c d) _ _ fun r => ?_
  have : u (Equiv.swap c d r) = u r := by
    by_cases h : r = c
    · subst h; simp [e]
    · by_cases k : r = d
      · subst k; simp [e]
      · rw [Equiv.swap_apply_of_ne_of_ne h k]
  simp only [Function.comp, this]

/-- With one ring turned over, or another: if neither shows, both have as many rings with each of the other's. -/
theorem as_many {C D : Type} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D] (w : C → D → GaussianInt) (a a' : C)
    (e : ∀ y : D → Bool × Bool, ∑ r, num (but a r) * ∑ b, w r b * num (y b) = ∑ r, num (but a' r) * ∑ b, w r b * num (y b)) (b : D) :
    w a b = w a' b := by
  let s : C → (D → Bool × Bool) → GaussianInt := fun a y => ∑ b, w a b * num (y b)
  have step : ∀ y, s a y = s a' y := by
    intro y
    have k : ∀ c : C, ∑ r, num (but c r) * s r y = ∑ r, s r y - 2 * s c y := by
      intro c
      have : ∀ r, num (but c r) * s r y = s r y - (if r = c then 2 * s r y else 0) := by intro r; rw [num_but]; split <;> ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e' : ∑ r, num (but a r) * s r y = ∑ r, num (but a' r) * s r y := e y
    rw [k, k] at e'
    exact mul_left_cancel₀ two_ne (by linear_combination -e')
  have all : ∀ c : C, s c (but b) = s c (fun _ => (false, false)) - 2 * w c b := by
    intro c
    show ∑ r, w c r * num (but b r) = ∑ r, w c r * num (false, false) - 2 * w c b
    have : ∀ r, w c r * num (but b r) = w c r * num (false, false) - (if r = b then 2 * w c r else 0) := by
      intro r; rw [num_but]; show _ = w c r * 1 - _; split <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have f := step (but b)
  rw [all, all, step] at f
  exact mul_left_cancel₀ two_ne (by linear_combination -f)

/-- **1. Nothing tells which, of either, exactly when there is one count for all.** -/
theorem nothing_tells_exactly_when_one_count [Nonempty A] [Nonempty B] (w : A → B → GaussianInt) (i : W 0) (j : W 1) :
    (NothingTellsOfTheOne W w ∧ NothingTellsOfTheOther W w) ↔ ∃ c, w = fun _ _ => c := by
  constructor
  · rintro ⟨h, k⟩
    have one : ∀ a a' b, w a b = w a' b := fun a a' b => as_many w a a' (fun y => by
      have := congrFun (congrFun (h (fun _ => i) (but a) (fun _ => j) y a a' rfl) i) j
      rw [but_exchanged, read_at_one_way, read_at_one_way] at this; exact this.symm) b
    have other : ∀ b b' a, w a b = w a b' := fun b b' a => as_many (fun b a => w a b) b b' (fun x => by
      have := congrFun (congrFun (k (fun _ => i) x (fun _ => j) (but b) b b' rfl) i) j
      rw [but_exchanged, read_changed_over, read_changed_over] at this; exact this.symm) a
    obtain ⟨a⟩ := ‹Nonempty A›; obtain ⟨b⟩ := ‹Nonempty B›
    exact ⟨w a b, funext fun a' => funext fun b' => (one a' a b').trans (other b' b a)⟩
  · rintro ⟨c, rfl⟩
    constructor
    · intro u x v y a a' e; funext p q
      rw [it_is_the_pair_but_for_the_count, it_is_the_pair_but_for_the_count, its_own_number_never_shows_it u x a a' e]
    · intro u x v y b b' e; funext p q
      rw [it_is_the_pair_but_for_the_count, it_is_the_pair_but_for_the_count, its_own_number_never_shows_it v y b b' e]

/-- **2. Feynman's fork.** Of anything at all that two hold together, ring by ring: either it is the product of their two numbers, but for
one count, or there are two rings of one of them, at one way, whose exchange it shows, though that one's own number does not. Never both. -/
theorem either_it_is_the_pair_or_it_tells_which [Nonempty A] [Nonempty B] (w : A → B → GaussianInt) (i : W 0) (j : W 1) :
    Xor (∃ c, ∀ u x v y, read (W := W) w u x v y = fun p q => c * (alone u x p * alone v y q))
      ((∃ (u : A → W 0) (x : A → Bool × Bool) (v : B → W 1) (y : B → Bool × Bool) (a a' : A), u a = u a' ∧
          alone u (x ∘ Equiv.swap a a') = alone u x ∧ read w u (x ∘ Equiv.swap a a') v y ≠ read w u x v y) ∨
        ∃ (u : A → W 0) (x : A → Bool × Bool) (v : B → W 1) (y : B → Bool × Bool) (b b' : B), v b = v b' ∧
          alone v (y ∘ Equiv.swap b b') = alone v y ∧ read w u x v (y ∘ Equiv.swap b b') ≠ read w u x v y) := by
  by_cases h : NothingTellsOfTheOne W w ∧ NothingTellsOfTheOther W w
  · obtain ⟨c, rfl⟩ := (nothing_tells_exactly_when_one_count w i j).1 h
    refine Or.inl ⟨⟨c, fun u x v y => funext fun p => funext fun q => it_is_the_pair_but_for_the_count c u x v y p q⟩, ?_⟩
    rintro (⟨u, x, v, y, a, a', e, -, n⟩ | ⟨u, x, v, y, b, b', e, -, n⟩)
    · exact n (h.1 u x v y a a' e)
    · exact n (h.2 u x v y b b' e)
  · refine Or.inr ⟨?_, ?_⟩
    · by_contra t
      push Not at t
      exact h ⟨fun u x v y a a' e => t.1 u x v y a a' e (its_own_number_never_shows_it u x a a' e),
        fun u x v y b b' e => t.2 u x v y b b' e (its_own_number_never_shows_it v y b b' e)⟩
    · rintro ⟨c, hc⟩
      refine h ⟨fun u x v y a a' e => ?_, fun u x v y b b' e => ?_⟩
      · rw [hc, hc, its_own_number_never_shows_it u x a a' e]
      · rw [hc, hc, its_own_number_never_shows_it v y b b' e]

/-- **3. So each with each, once.** Nothing tells which, something is held, and no fewer rings do it: one ring for each ring of the one with
each ring of the other, all alike at the start. -/
theorem each_with_each_once [Nonempty A] [Nonempty B] (k : Between A B) (i : W 0) (j : W 1)
    (h : NothingTellsOfTheOne W (net k) ∧ NothingTellsOfTheOther W (net k)) (live : ∃ a b, net k a b ≠ 0)
    (fewest : ∀ k' : Between A B, NothingTellsOfTheOne W (net k') ∧ NothingTellsOfTheOther W (net k') → (∃ a b, net k' a b ≠ 0) → rings k ≤ rings k') :
    ∃ q₀, ∀ a b q, k a b q = if q = q₀ then 1 else 0 := by
  have same : ∀ k' : Between A B, NothingTellsOfTheOne W (net k') ∧ NothingTellsOfTheOther W (net k') ↔
      FixedByTheOnesNumber W (net k') ∧ FixedByTheOthersNumber W (net k') := fun k' =>
    (nothing_tells_exactly_when_one_count (net k') i j).trans (exactly (net k') i j).symm
  exact EachWithEach.each_with_each_once k i j ⟨((same k).1 h).1, ((same k).1 h).2, live⟩ fun k' s => fewest k' ((same k').2 ⟨s.one, s.other⟩) s.live

/-- **4. The table with a pair missing tells which.** Two rings each, the first with the first and the second with the second: turn one of the
one's over, then exchange. Its own number is the same, and what the two hold is not. -/
theorem the_diagonal_tells : ¬ NothingTellsOfTheOne (fun _ => Unit) twice := by
  intro h
  have := congrFun (congrFun (h (fun _ => ()) (but 0) (fun _ => ()) (but 0) 0 1 rfl) ()) ()
  revert this
  rw [but_exchanged, read_at_one_way (W := fun _ => Unit), read_at_one_way (W := fun _ => Unit)]
  decide

end APFSib.NothingTellsWhich

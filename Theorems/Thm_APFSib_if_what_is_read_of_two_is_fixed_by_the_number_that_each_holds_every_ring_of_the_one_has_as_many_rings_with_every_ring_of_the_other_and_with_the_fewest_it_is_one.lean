/-
name: APFSib_if_what_is_read_of_two_is_fixed_by_the_number_that_each_holds_every_ring_of_the_one_has_as_many_rings_with_every_ring_of_the_other_and_with_the_fewest_it_is_one
title: If what is read of two is fixed by the number that each holds, every ring of the one has as many rings with every ring of the other, and with the fewest it is one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, each with each once (Closet sib/Research/Each_with_each_once_2026-12-23), on the author's "Yes" to him of 11:06, 23 December 2026; research, carried under record 196. Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 How many rings stand between a ring of the one and a ring of the other is left open, and so is how each was turned at the start.
 1. the_number_does_not_say_which: which ring is turned over is not in the number.
 2. no_ring_of_the_one_is_told, one_count_for_all, exactly: what is read is fixed by the two numbers exactly when there is one count for all pairs.
 3. it_is_the_pair_but_for_the_count, each_with_each_once: then it is the product times that count; and if it is not nought and no fewer rings do it, there is one ring for each pair, all alike at the start.
 4. it_is_the_place_of_both: so it is the place of row 4558.
 5. Controls. it_says_which_ring: a table with a pair missing and a pair twice says which ring was turned. nothing_is_fixed_too, any_count_will_do: why "something is held" and "the fewest" are asked. it_does_not_give_the_way_round:
    the product with the second read back is fixed by the two numbers as well.
note: That what two hold together is fixed by the number that each holds is a premise, and is exactly as strong as one count for all. It is not P9 if the held rings keep a record of which was turned (record 154). P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AnyCountOfRingsBetweenEachRingOfTheOneAndEachOfTheOther
import Theorems.Thm_APFSib_the_proposition_if_each_ring_at_a_place_of_two_is_a_way_of_everything_there_a_step_of_either_is_one_act_and_what_is_read_is_the_sum_of_its_pairs_and_no_ring_is_left_out
import Definitions.Def_APFSib_APlaceOfAnyThingsWithHeldRingsAtTheirWaysAStepOfEachAndWhatIsRead

set_option autoImplicit false

namespace APFSib.EachWithEach

open APFSib.Proposition

variable {A B : Type} [Fintype A] [Fintype B]

variable {W : Fin 2 → Type} [∀ t, DecidableEq (W t)]

theorem num_but {C : Type} [DecidableEq C] (c d : C) : num (but c d) = if d = c then -1 else 1 := by
  unfold but; split <;> rfl

/-- which ring is turned over is not in the number -/
theorem the_number_does_not_say_which {C X : Type} [Fintype C] [DecidableEq C] [DecidableEq X] (o : X) (c d : C) :
    alone (fun _ : C => o) (but c) = alone (fun _ => o) (but d) := by
  funext i
  unfold alone
  by_cases h : o = i
  · simp only [h, if_true, num_but]
    have e : ∀ c : C, ∑ r : C, (if r = c then (-1 : GaussianInt) else 1) = (Fintype.card C : GaussianInt) - 2 := by
      intro c
      have : ∀ r : C, (if r = c then (-1 : GaussianInt) else 1) = 1 - (if r = c then 2 else 0) := by intro r; split <;> ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    rw [e, e]
  · simp [h]

/-- With all at one way, what is read is the plain sum. -/
theorem read_at_one_way (w : A → B → GaussianInt) (i : W 0) (j : W 1) (x : A → Bool × Bool) (y : B → Bool × Bool) :
    read w (fun _ => i) x (fun _ => j) y i j = ∑ a, num (x a) * ∑ b, w a b * num (y b) := by
  unfold read
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [and_self, if_true]; ring

theorem two_ne : (2 : GaussianInt) ≠ 0 := by decide

/-- **1. If the one's number fixes it, no ring of the one is told from another:** each has as many rings with `b`. -/
theorem no_ring_of_the_one_is_told [DecidableEq A] [DecidableEq B] (w : A → B → GaussianInt) (i : W 0) (j : W 1) (h : FixedByTheOnesNumber W w) (a a' : A) (b : B) : w a b = w a' b := by
  let s : A → (B → Bool × Bool) → GaussianInt := fun a y => ∑ b, w a b * num (y b)
  have step : ∀ y, s a y = s a' y := by
    intro y
    have e := congrFun (congrFun (h (fun _ => i) (fun _ => i) (but a) (but a') (fun _ => j) y (the_number_does_not_say_which i a a')) i) j
    rw [read_at_one_way, read_at_one_way] at e
    have k : ∀ c : A, ∑ r, num (but c r) * s r y = ∑ r, s r y - 2 * s c y := by
      intro c
      have : ∀ r, num (but c r) * s r y = s r y - (if r = c then 2 * s r y else 0) := by intro r; rw [num_but]; split <;> ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e' : ∑ r, num (but a r) * s r y = ∑ r, num (but a' r) * s r y := e
    rw [k, k] at e'
    exact mul_left_cancel₀ two_ne (by linear_combination -e')
  have all : ∀ c : A, s c (but b) = s c (fun _ => (false, false)) - 2 * w c b := by
    intro c
    show ∑ r, w c r * num (but b r) = ∑ r, w c r * num (false, false) - 2 * w c b
    have : ∀ r, w c r * num (but b r) = w c r * num (false, false) - (if r = b then 2 * w c r else 0) := by
      intro r; rw [num_but]; show _ = w c r * 1 - _; split <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have f := step (but b)
  rw [all, all, step] at f
  exact mul_left_cancel₀ two_ne (by linear_combination -f)

/-- what is read, with the two named the other way about -/
theorem read_changed_over (w : A → B → GaussianInt) (i : W 0) (j : W 1) (x : A → Bool × Bool) (y : B → Bool × Bool) :
    read w (fun _ => i) x (fun _ => j) y i j = ∑ b, num (y b) * ∑ a, w a b * num (x a) := by
  rw [read_at_one_way]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- **2. One count for all.** If what is read is fixed by the two numbers, every ring of the one has as many rings with every ring of the
other. -/
theorem one_count_for_all [DecidableEq A] [DecidableEq B] (w : A → B → GaussianInt) (i : W 0) (j : W 1) (h : FixedByTheOnesNumber W w) (k : FixedByTheOthersNumber W w)
    (a a' : A) (b b' : B) : w a b = w a' b' := by
  rw [no_ring_of_the_one_is_told w i j h a a' b]
  -- the same argument, with the other in the one's place
  let s : B → (A → Bool × Bool) → GaussianInt := fun b x => ∑ a, w a b * num (x a)
  have step : ∀ x, s b x = s b' x := by
    intro x
    have e := congrFun (congrFun (k (fun _ => i) x (fun _ => j) (fun _ => j) (but b) (but b') (the_number_does_not_say_which j b b')) i) j
    rw [read_changed_over, read_changed_over] at e
    have q : ∀ c : B, ∑ r, num (but c r) * s r x = ∑ r, s r x - 2 * s c x := by
      intro c
      have : ∀ r, num (but c r) * s r x = s r x - (if r = c then 2 * s r x else 0) := by intro r; rw [num_but]; split <;> ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e' : ∑ r, num (but b r) * s r x = ∑ r, num (but b' r) * s r x := e
    rw [q, q] at e'
    exact mul_left_cancel₀ two_ne (by linear_combination -e')
  have all : ∀ c : B, s c (but a') = s c (fun _ => (false, false)) - 2 * w a' c := by
    intro c
    show ∑ r, w r c * num (but a' r) = ∑ r, w r c * num (false, false) - 2 * w a' c
    have : ∀ r, w r c * num (but a' r) = w r c * num (false, false) - (if r = a' then 2 * w r c else 0) := by
      intro r; rw [num_but]; show _ = w r c * 1 - _; split <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have f := step (but a')
  rw [all, all, step] at f
  exact mul_left_cancel₀ two_ne (by linear_combination -f)

/-- **3. And then it is the pair, but for that count.** -/
theorem it_is_the_pair_but_for_the_count (c : GaussianInt) (u : A → W 0) (x : A → Bool × Bool) (v : B → W 1) (y : B → Bool × Bool) (i : W 0) (j : W 1) :
    read (fun _ _ => c) u x v y i j = c * (alone u x i * alone v y j) := by
  unfold read alone
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases p : u a = i <;> by_cases q : v b = j <;> simp [p, q]

/-- **4. Exactly.** What is read is fixed by the two numbers just when there is one count for all. -/
theorem exactly [DecidableEq A] [DecidableEq B] (w : A → B → GaussianInt) (i : W 0) (j : W 1) [Nonempty A] [Nonempty B] :
    (FixedByTheOnesNumber W w ∧ FixedByTheOthersNumber W w) ↔ ∃ c, w = fun _ _ => c := by
  constructor
  · rintro ⟨h, k⟩
    obtain ⟨a⟩ := ‹Nonempty A›; obtain ⟨b⟩ := ‹Nonempty B›
    exact ⟨w a b, funext fun a' => funext fun b' => one_count_for_all w i j h k a' a b' b⟩
  · rintro ⟨c, rfl⟩
    constructor
    · intro u u' x x' v y e; funext p q; rw [it_is_the_pair_but_for_the_count, it_is_the_pair_but_for_the_count, e]
    · intro u x v v' y y' e; funext p q; rw [it_is_the_pair_but_for_the_count, it_is_the_pair_but_for_the_count, e]

theorem all_four (f : Bool × Bool → ℕ) : ∑ q, f q = f (false, false) + f (false, true) + f (true, false) + f (true, true) := by
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; ring

omit [Fintype A] [Fintype B] in
theorem net_once : net (once : Between A B) = fun _ _ => 1 := by
  funext a b; unfold net once
  simp [num]

/-- **5. Each with each, once.** Let what is read be fixed by the two numbers, let it not be nought, and let no fewer rings do it. Then
there is one ring for each ring of the one with each ring of the other, and at the start all of these stood alike. -/
theorem each_with_each_once [DecidableEq A] [DecidableEq B] (k : Between A B) (i : W 0) (j : W 1) (h : Serves W k)
    (fewest : ∀ k' : Between A B, Serves W k' → rings k ≤ rings k') : ∃ q₀, ∀ a b q, k a b q = if q = q₀ then 1 else 0 := by
  obtain ⟨a₀, b₀, n⟩ := h.live
  have : Nonempty A := ⟨a₀⟩
  have : Nonempty B := ⟨b₀⟩
  obtain ⟨c, hc⟩ := (exactly (net k) i j).1 ⟨h.one, h.other⟩
  have val : ∀ a b, net k a b = c := fun a b => congrFun (congrFun hc a) b
  have cn : c ≠ 0 := fun e => n ((val a₀ b₀).trans e)
  have least : ∀ a b, 1 ≤ ∑ q, k a b q := by
    intro a b
    by_contra z
    have z0 : ∑ q, k a b q = 0 := by omega
    have each : ∀ q, k a b q = 0 := fun q => (Finset.sum_eq_zero_iff.1 z0) q (Finset.mem_univ q)
    exact cn ((val a b).symm.trans (by unfold net; simp [each]))
  have s₁ : Serves W (once : Between A B) := by
    have e := (exactly (W := W) (net (once : Between A B)) i j).2 ⟨1, net_once⟩
    exact ⟨e.1, e.2, a₀, b₀, by rw [net_once]; exact one_ne_zero⟩
  have le := fewest once s₁
  have r₁ : rings (once : Between A B) = ∑ _a : A, ∑ _b : B, 1 := by
    unfold rings once
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [all_four]; decide
  rw [r₁] at le
  have eqs : ∀ a b, ∑ q, k a b q = 1 := by
    have ge : ∀ a, ∑ _b : B, 1 ≤ ∑ b, ∑ q, k a b q := fun a => Finset.sum_le_sum fun b _ => least a b
    have tot : ∑ _a : A, ∑ _b : B, 1 = ∑ a, ∑ b, ∑ q, k a b q := le_antisymm (Finset.sum_le_sum fun a _ => ge a) le
    have row := (Finset.sum_eq_sum_iff_of_le fun a _ => ge a).1 tot
    intro a b
    exact ((Finset.sum_eq_sum_iff_of_le fun b _ => least a b).1 (row a (Finset.mem_univ a)) b (Finset.mem_univ b)).symm
  have pick : ∀ a b, ∃ q, ∀ p, k a b p = if p = q then 1 else 0 := by
    intro a b
    have e := eqs a b
    rw [all_four] at e
    have : (k a b (false, false) = 1 ∧ k a b (false, true) = 0 ∧ k a b (true, false) = 0 ∧ k a b (true, true) = 0) ∨
        (k a b (false, false) = 0 ∧ k a b (false, true) = 1 ∧ k a b (true, false) = 0 ∧ k a b (true, true) = 0) ∨
        (k a b (false, false) = 0 ∧ k a b (false, true) = 0 ∧ k a b (true, false) = 1 ∧ k a b (true, true) = 0) ∨
        (k a b (false, false) = 0 ∧ k a b (false, true) = 0 ∧ k a b (true, false) = 0 ∧ k a b (true, true) = 1) := by omega
    rcases this with ⟨p, q, r, s⟩ | ⟨p, q, r, s⟩ | ⟨p, q, r, s⟩ | ⟨p, q, r, s⟩
    · exact ⟨(false, false), by rintro ⟨x, y⟩; cases x <;> cases y <;> simp [p, q, r, s]⟩
    · exact ⟨(false, true), by rintro ⟨x, y⟩; cases x <;> cases y <;> simp [p, q, r, s]⟩
    · exact ⟨(true, false), by rintro ⟨x, y⟩; cases x <;> cases y <;> simp [p, q, r, s]⟩
    · exact ⟨(true, true), by rintro ⟨x, y⟩; cases x <;> cases y <;> simp [p, q, r, s]⟩
  have num_of : ∀ a b q, (∀ p, k a b p = if p = q then 1 else 0) → num q = c := by
    intro a b q hq
    rw [← val a b]; unfold net
    simp [hq]
  have inj : ∀ p q : Bool × Bool, num p = num q → p = q := by decide
  obtain ⟨q₀, h₀⟩ := pick a₀ b₀
  refine ⟨q₀, fun a b => ?_⟩
  obtain ⟨q, hq⟩ := pick a b
  have : q = q₀ := inj _ _ ((num_of a b q hq).trans (num_of a₀ b₀ q₀ h₀).symm)
  rw [← this]; exact hq

/-- **6. So it is the place of the proposition,** `both`, with its product. -/
theorem it_is_the_place_of_both (u : A → W 0) (x : A → Bool × Bool) (v : B → W 1) (y : B → Bool × Bool)
    {F : Bool × Bool → Bool × Bool → Bool × Bool} (f : ForBoth F) (i : W 0) (j : W 1) :
    read (fun _ _ => 1) u x v y i j = (both u v).reads (fun p => F (x p.1) (y p.2)) i j := by
  rw [it_is_the_pair_but_for_the_count, (what_is_read_is_the_pair_of_their_two_numbers u v x y f i j).2]; simp

/-- **Leave out "fixed by the numbers":** as many rings, as many for each, and it says which ring was turned. -/
theorem it_says_which_ring : ¬ FixedByTheOnesNumber (fun _ => Unit) twice ∧ ∑ a, ∑ b, twice a b = ∑ _a : Fin 2, ∑ _b : Fin 2, (1 : GaussianInt) := by
  refine ⟨fun h => ?_, by decide⟩
  have := no_ring_of_the_one_is_told twice () () h 0 1 0
  exact absurd this (by decide)

/-- **Leave out "something is held":** no ring at all is fixed by the numbers too. -/
theorem nothing_is_fixed_too : FixedByTheOnesNumber (fun _ => Unit) (fun (_ : Fin 2) (_ : Fin 2) => 0) :=
  ((exactly (W := fun _ => Unit) (fun (_ : Fin 2) (_ : Fin 2) => 0) () ()).2 ⟨0, rfl⟩).1

/-- **Leave out "no fewer":** every count will do, and what is read is the pair times a common number. -/
theorem any_count_will_do (c : GaussianInt) : FixedByTheOnesNumber W (fun (_ : A) (_ : B) => c) :=
  fun u u' x x' v y e => by funext p q; rw [it_is_the_pair_but_for_the_count, it_is_the_pair_but_for_the_count, e]

/-- **It does not give the way round.** The pair with the other's number mirrored is fixed by the two numbers as well. -/
theorem it_does_not_give_the_way_round (u u' : A → W 0) (x x' : A → Bool × Bool) (v : B → W 1) (y : B → Bool × Bool) (e : alone u x = alone u' x')
    (i : W 0) (j : W 1) : alone u x i * star (alone v y j) = alone u' x' i * star (alone v y j) := by rw [e]

end APFSib.EachWithEach

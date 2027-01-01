/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import EveryTrial
import MinimalMeter

/-!
**Trials that are read off a meter.**

In `OneFact.lean` it was put in that one answer comes each time. Here it is not. What is put in is that a trial has one meter, and that each place left over in the trial tries it once, in some order.
That one answer comes, and that an answer with nothing left never comes, are then theorems of the page. And so is Born's rule, with how often a count of trials, on what `OneFact.lean` asks of that count.
-/

set_option autoImplicit false

open Matrix Complex Filter Topology
open scoped ComplexOrder

namespace Minimal

open Simple (Bits turn Step step steps score self done Joined)

variable {n : ℕ} {m : ℕ → ℕ} (σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n))

/-! ## 1. The places that are left over -/

/-- how many of the `2n` outputs read alike, and how many unlike -/
def alike (e x : Bits n) : ℕ := ∑ a, (((e a).1 == (x a).1).toNat + ((e a).2 == (x a).2).toNat)
def unlike (e x : Bits n) : ℕ := ∑ a, (((e a).1 != (x a).1).toNat + ((e a).2 != (x a).2).toNat)

theorem alike_and_unlike (e x : Bits n) : (alike e x : ℤ) - unlike e x = 2 * score e x := by
  have one : ∀ p q : Bool, ((p == q).toNat : ℤ) + (p != q).toNat = 1 := by decide
  have all : (alike e x : ℤ) + unlike e x = 2 * n := by
    simp only [alike, unlike]; push_cast; rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun a _ => show ((((e a).1 == (x a).1).toNat : ℤ) + ((e a).2 == (x a).2).toNat) + (((e a).1 != (x a).1).toNat + ((e a).2 != (x a).2).toNat) = 2 by
      linear_combination one (e a).1 (x a).1 + one (e a).2 (x a).2]
    simp; ring
  have s : score e x = (alike e x : ℤ) - n := rfl
  rw [s]; linarith

/-- **told every one against every one, the places alike less the places unlike.** Each unlike is set beside an alike, and the two leave nothing. This many are left -/
def leftOver (H : List (Bits n)) : ℕ := (2 * self H).toNat

theorem left_over_is (H : List (Bits n)) : ((H.map fun e => (H.map fun x => (alike e x : ℤ) - unlike e x).sum).sum) = leftOver H := by
  have e : ((H.map fun e => (H.map fun x => (alike e x : ℤ) - unlike e x).sum).sum) = 2 * self H := by
    simp only [alike_and_unlike, self, List.sum_map_mul_left]
  have p : 0 ≤ self H := by exact_mod_cast self0 H
  rw [e, leftOver, Int.toNat_of_nonneg (by positivity)]

theorem left_over_real (H : List (Bits n)) : (leftOver H : ℝ) = 2 * self H := by
  have p : 0 ≤ self H := by exact_mod_cast self0 H
  have : ((leftOver H : ℕ) : ℤ) = 2 * self H := Int.toNat_of_nonneg (by positivity)
  exact_mod_cast this

/-- the places left over in a trial, each with the answer that it is of -/
abbrev Trial.Place (T : Trial n) : Type := Σ i : T.ι, Fin (leftOver (T.left i))

/-- **something is always left** -/
theorem something_is_left {T : Trial n} (a : Asked σ T) : 0 < Fintype.card T.Place := by
  have h := always_live σ a
  have : (0 : ℝ) < ((∑ i, leftOver (T.left i) : ℕ) : ℝ) := by
    push_cast; simp only [left_over_real]; rw [← Finset.mul_sum]; positivity
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact_mod_cast this

open Classical in
theorem how_many_are_his (T : Trial n) (e : Fin (Fintype.card T.Place) ≃ T.Place) (i : T.ι) : (Finset.univ.filter fun v => (e v).1 = i).card = leftOver (T.left i) := by
  rw [Finset.card_equiv (t := Finset.univ.filter fun p : T.Place => p.1 = i) e (by simp), Finset.card_filter, Fintype.sum_sigma, Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun k _ => if_neg hj) (by simp)]
  simp

theorem his_part {T : Trial n} (i : T.ι) : (leftOver (T.left i) : ℝ) / (Fintype.card T.Place : ℝ) = shareOf T i := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; push_cast; simp only [left_over_real]
  rw [← Finset.mul_sum, shareOf, mul_div_mul_left _ _ (by norm_num)]

/-! ## 2. A trial read off a meter -/

/-- an order in which the places left over come to the meter -/
abbrev Order (T : Trial n) : Type := Fin (Fintype.card T.Place) ≃ T.Place

/-- the answers that try, in that order -/
def Order.tries {T : Trial n} (o : Order T) : List T.ι := (List.finRange _).map fun k => (o k).1

/-- the answer that tries first -/
def firstOf {T : Trial n} (a : Asked σ T) (o : Order T) : T.ι := (o ⟨0, something_is_left σ a⟩).1

theorem tries_are {T : Trial n} (a : Asked σ T) (o : Order T) : ∃ l, o.tries = firstOf σ a o :: l := by
  have h := something_is_left σ a
  have : ∀ (N : ℕ) (hN : 0 < N) (f : Fin N → T.ι), ∃ l, (List.finRange N).map f = f ⟨0, hN⟩ :: l := by
    intro N hN f; obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [List.finRange_succ]; exact ⟨_, rfl⟩
  exact this _ h _

/-- **1. One answer comes, and it is one that has something left.** Take any trial, any order of its places, and any meter that is ready. When all have tried, just one answer is recorded. It is the first
one's, it has cost one record, and nothing can undo it -/
theorem one_answer_comes {T : Trial n} (a : Asked σ T) (o : Order T) {N k : ℕ} {θ : Fin k → Equiv.Perm (Fin (N + 1))} (μ : Meter θ T.ι) (P : Page N) (h : μ.Ready P) :
    (∃! i, (μ.slot i, false) ∈ (run θ (μ.tries o.tries) P).book) ∧ (run θ (μ.tries o.tries) P).book = insert (μ.slot (firstOf σ a o), false) P.book ∧
      (run θ (μ.tries o.tries) P).book.card = P.book.card + 1 ∧ (¬ ∃ w, run θ w (run θ (μ.tries o.tries) P) = P) ∧ self (T.left (firstOf σ a o)) ≠ 0 := by
  classical
  obtain ⟨l, e⟩ := tries_are σ a o
  have ne : o.tries ≠ [] := by rw [e]; exact List.cons_ne_nil _ _
  refine ⟨μ.just_one_answer _ ne P h, by rw [e]; exact (μ.the_first_has_it _ l P h).1, μ.it_costs_one _ ne P h, μ.it_can_not_be_undone _ ne P h, fun z => ?_⟩
  have : Fin (leftOver (T.left (firstOf σ a o))) := (o ⟨0, something_is_left σ a⟩).2
  rw [leftOver, z] at this; exact this.elim0

/-- **2. What leaves nothing never comes.** It has no place to try with -/
theorem what_leaves_nothing_never_comes {T : Trial n} (a : Asked σ T) (i : T.ι) (z : self (T.left i) = 0) (o : Order T) : firstOf σ a o ≠ i := fun e => by
  have : Fin (leftOver (T.left (firstOf σ a o))) := (o ⟨0, something_is_left σ a⟩).2
  rw [leftOver, e, z] at this; exact this.elim0

/-- **3. With a meter for each launch, every answer would come.** Let an answer try alone, on a meter of its own, and it is recorded there. So that the trial has one meter is what makes the answer one -/
theorem with_a_meter_each {ι : Type} {N k : ℕ} {θ : Fin k → Equiv.Perm (Fin (N + 1))} (μ : Meter θ ι) (P : Page N) (h : μ.Ready P) (i : ι) : (μ.slot i, false) ∈ (run θ (μ.tries [i]) P).book := by
  classical exact (μ.the_first_has_it i [] P h).2.stands

/-! ## 3. How often -/

open Classical in
/-- **4. Out of all the orders,** the part in which answer `i` is first is its share. This is a count of orders. No chance is spoken of -/
theorem out_of_all_the_orders {T : Trial n} (a : Asked σ T) (o : Order T) (i : T.ι) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin (Fintype.card T.Place)) => firstOf σ a (π.trans o) = i).card : ℝ) / Fintype.card (Equiv.Perm (Fin (Fintype.card T.Place))) = shareOf T i := by
  have h := something_is_left σ a
  have key : ∀ (N : ℕ) (hN : 0 < N) (f : Fin N → T.ι), ((Finset.univ.filter fun π : Equiv.Perm (Fin N) => f (π ⟨0, hN⟩) = i).card : ℝ) / Fintype.card (Equiv.Perm (Fin N)) = (Finset.univ.filter fun v => f v = i).card / N := by
    intro N hN f; obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have := first_of_all_the_orders f i
    have c : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (M + 1))) := by exact_mod_cast Fintype.card_pos
    rw [div_eq_div_iff c.ne' (by positivity)]
    have t : ((Finset.univ.filter fun π : Equiv.Perm (Fin (M + 1)) => f (π 0) = i).card : ℝ) * (M + 1) = Fintype.card (Equiv.Perm (Fin (M + 1))) * (Finset.univ.filter fun v => f v = i).card := by exact_mod_cast this
    push_cast; rw [mul_comm ((Finset.univ.filter fun v => f v = i).card : ℝ)]; exact t
  have := key _ h fun v => (o v).1
  rw [how_many_are_his T o i, his_part i] at this
  exact this

/-- **Trials that are read off a meter.** In each trial the places left over come to its one meter in some order.
`settled` and `fact` are what `World` asks, said of the answer that comes first. That there is one is not asked -/
structure Metered where
  order : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → Order T
  settled : ∀ {n : ℕ} {T : Trial n} (a : Asked σ T) (i : T.ι), ∃ q, RateOf (fun j => firstOf σ a (order a j)) i q
  fact : ∀ {n n' : ℕ} {T' T : Trial n} {U' U : Trial n'} {a' : Asked σ T'} {a : Asked σ T} {b' : Asked σ U'} {b : Asked σ U} {π : T'.ι → T.ι} {π' : U'.ι → U.ι} (β : T.ι ≃ U.ι),
    Through σ a' a π → Through σ b' b π' → Alike T U β → ∀ i q, RateOf (fun j => π (firstOf σ a' (order a' j))) i q → RateOf (fun j => π' (firstOf σ b' (order b' j))) (β i) q

variable {σ} in
/-- so it is a world, and one answer comes in it because of the meter -/
def Metered.world (M : Metered σ) : World σ := ⟨fun a j => firstOf σ a (M.order a j), M.settled, M.fact⟩

variable {σ} in
/-- **5. Born's rule, with one answer no longer put in.** Trial after trial, what the meter records is an answer that has something left, and each answer is recorded as often as its share -/
theorem read_off_the_meter (M : Metered σ) (hσ : ∀ n, Joined (σ n)) {T : Trial n} (a : Asked σ T) :
    (∀ (j : ℕ) {N k : ℕ} {θ : Fin k → Equiv.Perm (Fin (N + 1))} (μ : Meter θ T.ι) (P : Page N), μ.Ready P → ∃! i, (μ.slot i, false) ∈ (run θ (μ.tries (M.order a j).tries) P).book) ∧
    (∀ i, self (T.left i) = 0 → ∀ j, M.world.comes a j ≠ i) ∧ ∀ i, RateOf (M.world.comes a) i (shareOf T i) :=
  ⟨fun j _ _ _ μ P h => (one_answer_comes σ a (M.order a j) μ P h).1, fun i z j => what_leaves_nothing_never_comes σ a i z _, M.world.every_trial_counted hσ a⟩

/-- **6. And there are such trials:** let the places take turns at coming first -/
theorem there_are_such_trials : ∃ M : Metered σ, ∀ {n : ℕ} {T : Trial n} (a : Asked σ T) (i : T.ι), RateOf (M.world.comes a) i (shareOf T i) := by
  classical
  let e : ∀ {n : ℕ} (T : Trial n), Order T := fun T => (Fintype.equivFin T.Place).symm
  let ord : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → Order T := fun {n T} a j => (Equiv.swap ⟨0, something_is_left σ a⟩ ⟨j % _, Nat.mod_lt j (something_is_left σ a)⟩).trans (e T)
  have first : ∀ {n : ℕ} {T : Trial n} (a : Asked σ T) (j : ℕ), firstOf σ a (ord a j) = (e T ⟨j % _, Nat.mod_lt j (something_is_left σ a)⟩).1 := fun a j => by
    simp only [firstOf, ord, Equiv.trans_apply, Equiv.swap_apply_left]
  have rate : ∀ {n : ℕ} {T : Trial n} (a : Asked σ T) (i : T.ι), RateOf (fun j => firstOf σ a (ord a j)) i (shareOf T i) := fun {n T} a i => by
    simp only [first]
    have := rates_under (each_in_turn _ (something_is_left σ a)) (fun v => (e T v).1) i
    convert this using 1
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, ← his_part i, ← how_many_are_his T (e T) i]
  refine ⟨⟨ord, fun a i => ⟨_, rate a i⟩, ?_⟩, fun a i => rate a i⟩
  intro n n' T' T U' U a' a b' b π π' β h h' al i q hq
  have e1 := rates_under (rate a') π i
  have e2 := rates_under (rate b') π' (β i)
  rw [share_through σ h'] at e2
  rw [share_through σ h] at e1
  rw [rate_one_value hq e1, ← share_alike β al i]; exact e2

end Minimal
#print axioms Minimal.left_over_is
#print axioms Minimal.one_answer_comes
#print axioms Minimal.what_leaves_nothing_never_comes
#print axioms Minimal.with_a_meter_each
#print axioms Minimal.out_of_all_the_orders
#print axioms Minimal.read_off_the_meter
#print axioms Minimal.there_are_such_trials

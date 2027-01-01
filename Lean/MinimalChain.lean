/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalPage
import Mathlib.Tactic.Ring

/-!
**What each record buys, from none to five, on the minimal page.** And its frames.
-/

set_option autoImplicit false

namespace Minimal

open Simple (Bits turn step steps)

variable {n m : ℕ}

/-! ## 1. Each record halves what is left -/

/-- everything that a page might read -/
abbrev Readings (n : ℕ) : Type := Output n → Bool

/-- the readings that a set of records leaves open: each recorded output stands marked -/
def leftOpen (K : Finset (Output n)) : Finset (Readings n) := Finset.univ.filter fun r => ∀ o ∈ K, r o = true

/-- a reading with one output turned over -/
def turnOver (o : Output n) (r : Readings n) : Readings n := Function.update r o (!r o)

theorem turnOver_twice (o : Output n) (r : Readings n) : turnOver o (turnOver o r) = r := by
  funext k; by_cases h : k = o
  · subst h; simp [turnOver]
  · simp [turnOver, h]

/-- **1. Each new record halves what is left open** -/
theorem each_record_halves (K : Finset (Output n)) (o : Output n) (h : o ∉ K) : (leftOpen K).card = 2 * (leftOpen (insert o K)).card := by
  have a : leftOpen (insert o K) = (leftOpen K).filter fun r => r o = true := by
    ext r; simp only [leftOpen, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, forall_eq_or_imp]; exact and_comm
  have b : ((leftOpen K).filter fun r => ¬ r o = true).card = ((leftOpen K).filter fun r => r o = true).card := by
    refine Finset.card_bij' (fun r _ => turnOver o r) (fun r _ => turnOver o r) ?_ ?_ (fun r _ => turnOver_twice o r) (fun r _ => turnOver_twice o r)
    all_goals
      intro r hr
      simp only [leftOpen, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      refine ⟨fun k hk => ?_, by simp [turnOver, hr.2]⟩
      rw [turnOver, Function.update_of_ne (show k ≠ o from fun e => h (e ▸ hk))]; exact hr.1 k hk
  rw [a, ← Finset.card_filter_add_card_filter_not (s := leftOpen K) (fun r => r o = true), b]; ring

/-- so of `n` rings there are `4 ^ n` readings with no record, and `2 ^ (2 n - k)` with `k` -/
theorem how_many_are_left (K : Finset (Output n)) : (leftOpen K).card * 2 ^ K.card = 4 ^ n := by
  induction K using Finset.induction_on with
  | empty => simp [leftOpen, Finset.card_univ, Fintype.card_prod, pow_mul, mul_comm n 2]
  | insert o K h ih => rw [Finset.card_insert_of_notMem h, pow_succ, ← ih, each_record_halves K o h]; ring

/-- as it reads, for or against -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- **2. What is left open, all together, shows what is recorded and nothing else** -/
theorem together_they_show_the_record (K : Finset (Output n)) (o : Output n) : ∑ r ∈ leftOpen K, sgn (r o) = if o ∈ K then ((leftOpen K).card : ℤ) else 0 := by
  split_ifs with h
  · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) fun r hr => by simp only [leftOpen, Finset.mem_filter] at hr; simp [sgn, hr.2 o h]]; simp
  · refine Finset.sum_involution (fun r _ => turnOver o r) ?_ ?_ ?_ (fun r _ => turnOver_twice o r)
    · intro r _; cases e : r o <;> simp [sgn, turnOver, e]
    · intro r _ _ e; have := congrFun e o; simp [turnOver] at this
    · intro r hr
      simp only [leftOpen, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      intro k hk; rw [turnOver, Function.update_of_ne (show k ≠ o from fun e => h (e ▸ hk))]; exact hr k hk

/-- how many yes-or-no's a set of records leaves open -/
def stillOpen (K : Finset (Output n)) : ℕ := Nat.log 2 (leftOpen K).card

/-- **3. What is open and what is recorded make up the whole** -/
theorem the_balance (K : Finset (Output n)) : stillOpen K + K.card = 2 * n ∧ (leftOpen K).card = 2 ^ stillOpen K := by
  have le : K.card ≤ 2 * n := (Finset.card_le_univ K).trans (by simp [Fintype.card_prod, mul_comm])
  have e : (leftOpen K).card = 2 ^ (2 * n - K.card) := by
    have := how_many_are_left K
    have q : (4 : ℕ) ^ n = 2 ^ (2 * n - K.card) * 2 ^ K.card := by rw [← pow_add, Nat.sub_add_cancel le, pow_mul]; norm_num
    exact Nat.eq_of_mul_eq_mul_right (pow_pos two_pos _) (this.trans q)
  have l : stillOpen K = 2 * n - K.card := by rw [stillOpen, e]; exact Nat.log_pow (by norm_num) _
  exact ⟨by omega, by rw [l, e]⟩

/-! ## 2. None to four, on two rings -/

/-- **4. Two rings, record by record.** Readings left: 16, 8, 4, 2, 1, whichever outputs are recorded -/
theorem two_rings : ∀ K : Finset (Output 2), (leftOpen K).card = ![16, 8, 4, 2, 1] ⟨K.card, Nat.lt_succ_of_le (Finset.card_le_univ K)⟩ := by decide +kernel

variable (σ : Fin m → Equiv.Perm (Fin (n + 1)))

/-- **5. A full book tells no more.** Two pages that tell the truth, with every output recorded, read alike, and go on so whatever lines are crossed. Any number of rings -/
theorem a_full_book_tells_no_more (P P' : Page n) (t : P.True) (t' : P'.True) (f : P.book = Finset.univ) (f' : P'.book = Finset.univ) (w : List (Line n m)) :
    (run σ w P).book = (run σ w P').book ∧ (run σ w P).reads = (run σ w P').reads := by
  have one : ∀ Q : Page n, Q.True → Q.book = Finset.univ → (run σ w Q).book = Finset.univ ∧ (run σ w Q).reads = fun _ => (true, true) := fun Q t f => by
    have b : (run σ w Q).book = Finset.univ := Finset.univ_subset_iff.1 (f ▸ the_book_only_grows σ w Q)
    refine ⟨b, funext fun a => Prod.ext ?_ ?_⟩
    · exact the_truth_stays σ w Q t (a, false) (b ▸ Finset.mem_univ _)
    · exact the_truth_stays σ w Q t (a, true) (b ▸ Finset.mem_univ _)
  exact ⟨(one P t f).1.trans (one P' t' f').1.symm, (one P t f).2.trans (one P' t' f').2.symm⟩

/-! ## 3. The fifth -/

/-- three rings and the reference, and one mover, which exchanges the first two of the three -/
def exchange : Fin 1 → Equiv.Perm (Fin 4) := fun _ => Equiv.swap 1 2

/-- where both histories begin: the first two rings with both outputs marked, and the third with one -/
def start : Page 3 := ⟨![(false, false), (true, true), (true, true), (true, false)], ∅⟩

/-- the one history: nothing is done. The other: the first two are exchanged, and the third is turned half round -/
def changed : List (Line 3 1) := [.hold (.inr 0), .hold (.inl 3), .hold (.inl 3)]

def theFour : List (Line 3 1) := [.record (0, false), .record (0, true), .record (1, false), .record (1, true)]
def theThird : List (Line 3 1) := [.record (2, false), .record (2, true)]

/-- **6. Five says which.** Record the four outputs of the first two rings, and the same four records stand after either history. Record the third ring's as well, and a fifth stands after each, and it is not the same one -/
theorem five_says_which :
    (run exchange theFour start).book = (run exchange (changed ++ theFour) start).book ∧ (run exchange theFour start).book.card = 4 ∧
      (run exchange (theFour ++ theThird) start).book.card = 5 ∧ (run exchange (changed ++ theFour ++ theThird) start).book.card = 5 ∧
      (run exchange (theFour ++ theThird) start).book ≠ (run exchange (changed ++ theFour ++ theThird) start).book := by decide +kernel

/-! ## 4. Measured, mixed, and measured again -/

/-- **7. A record stops only what would change it.** With a record of the third ring standing, the first two are still exchanged and turned, and can be recorded after. The third ring's own line turns its other output over -/
theorem the_rest_goes_on :
    let P := run exchange [.record (2, false)] start
    let Q := run exchange [.hold (.inr 0), .hold (.inl 1), .hold (.inl 2), .hold (.inl 3), .hold (.inl 0), .record (0, true)] P
    P.book = {(2, false)} ∧ Q.book = {(2, false), (0, true)} ∧ Q.ring = ![(false, false), (false, true), (false, true), (true, true)] := by decide +kernel

/-- the same three rings, and one mover, which exchanges the reference and the first -/
def exchangeRef : Fin 1 → Equiv.Perm (Fin 4) := fun _ => Equiv.swap 0 1

/-- **and a mover of the reference goes until the first record, and then no more.** With nothing recorded, all is read against the ring that comes in. With one record standing, of any ring, the line does nothing -/
theorem the_reference_too :
    (run exchangeRef [.hold (.inr 0)] start).reads = ![(true, true), (false, false), (false, true)] ∧ start.reads = ![(true, true), (true, true), (true, false)] ∧
      let P := run exchangeRef [.record (2, false)] start
      P.book = {(2, false)} ∧ run exchangeRef [.hold (.inr 0)] P = P := by decide +kernel

/-! ## 5. Frames -/

/-- how many turns on from the blank a ring stands -/
def on : Place → ZMod 4
  | (false, false) => 0
  | (true, false) => 1
  | (true, true) => 2
  | (false, true) => 3

theorem on_turn : ∀ p : Place, on (turn p) = on p + 1 := by decide
theorem on_turns (k : ℕ) (p : Place) : on (turn^[k] p) = on p + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', on_turn, ih]; push_cast; ring

/-- **8. Turn a page's rings all alike, reference and all, and nothing it reads is changed** -/
theorem no_reading_sees_a_turn_of_the_page (k : ℕ) (P : Page n) : Page.reads ⟨fun a => turn^[k] (P.ring a), P.book⟩ = P.reads := by
  funext a
  show told (turn^[k] (P.ring 0)) (turn^[k] (P.ring a.succ)) = told (P.ring 0) (P.ring a.succ)
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', told_both, ih]

/-- the link from one page to another: how far on the second's reference stands from the first's -/
def link {X : Type*} (r : X → Place) (x y : X) : ZMod 4 := on (r y) - on (r x)

/-- **9. Turn each page by its own count, and the link takes up the difference** -/
theorem the_link_takes_up_the_difference {X : Type*} (r : X → Place) (g : X → ℕ) (x y : X) : link (fun x => turn^[g x] (r x)) x y = link r x y + g y - g x := by
  simp only [link, on_turns]; ring

/-- **10. Links that are only the difference of two references have no turn round a loop.** A field is not had from the references alone -/
theorem no_field_from_the_references {X : Type*} (r : X → Place) (x y z : X) : link r x y + link r y z + link r z x = 0 := by
  simp only [link]; ring

end Minimal
#print axioms Minimal.each_record_halves
#print axioms Minimal.how_many_are_left
#print axioms Minimal.together_they_show_the_record
#print axioms Minimal.the_balance
#print axioms Minimal.two_rings
#print axioms Minimal.a_full_book_tells_no_more
#print axioms Minimal.five_says_which
#print axioms Minimal.the_rest_goes_on
#print axioms Minimal.the_reference_too
#print axioms Minimal.no_reading_sees_a_turn_of_the_page
#print axioms Minimal.the_link_takes_up_the_difference
#print axioms Minimal.no_field_from_the_references

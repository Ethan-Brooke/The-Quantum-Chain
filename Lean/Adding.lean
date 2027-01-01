/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Counts

/-!
**What the tally gives of the adding.**

The question: does it follow from the tally that counts got in different ways add up?

A lot is some runs, each of which leaves a reading. Each is held against the same question, and what they cost is one bill. What a lot tells is how that bill changes with the question. A part of a bill that is the same whatever is asked tells nothing.
-/

set_option autoImplicit false

namespace Forcing

variable {S : Type} [Fintype S] [DecidableEq S]

/-- the bill of a lot, held against the question `e` -/
def lotBill (V : Finset S → ℝ) (F : List (S → Bool)) (e : S → Bool) : ℝ := (F.map fun x => V (kept x e)).sum

/-- **Told alike.** Ask any two questions of each lot. The one bill changes from the first question to the second by just what the other does -/
def ToldAlike (V : Finset S → ℝ) (F G : List (S → Bool)) : Prop := ∀ e e', lotBill V F e - lotBill V F e' = lotBill V G e - lotBill V G e'

/-- mark by mark, how many ways of the lot leave it on, less how many leave it off -/
def net (F : List (S → Bool)) (p : S) : ℝ := (F.map fun x => sg (x p)).sum

/-- every mark turned over -/
def over (x : S → Bool) : S → Bool := fun p => !x p

omit [DecidableEq S] in
/-- **Nets add** -/
theorem net_append (F G : List (S → Bool)) (p : S) : net (F ++ G) p = net F p + net G p := by simp [net]

variable {V : Finset S → ℝ} {ε : ℝ}

/-- **A lot's bill,** at one price for each record: half of all there is, for each way, and then what the net has to say to the question -/
theorem lot_bill (h : ∀ K, V K = ε * K.card) (F : List (S → Bool)) (e : S → Bool) : lotBill V F e = ε / 2 * (F.length * Fintype.card S + ∑ p, net F p * sg (e p)) := by
  have one : ∀ x : S → Bool, V (kept x e) = ε / 2 * (Fintype.card S + ∑ p, sg (x p) * sg (e p)) := fun x => by
    have : ((kept x e).card : ℝ) = ∑ p, (1 + sg (x p) * sg (e p)) / 2 := by
      rw [kept, Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun p _ => by cases x p <;> cases e p <;> norm_num [sg]
    rw [h, this, ← Finset.sum_div, Finset.sum_add_distrib]; simp; ring
  induction F with
  | nil => simp [lotBill, net]
  | cons x F ih =>
    have c : lotBill V (x :: F) e = V (kept x e) + lotBill V F e := by simp [lotBill]
    have d : ∀ p, net (x :: F) p = sg (x p) + net F p := fun p => by simp [net]
    simp only [c, ih, one, d, add_mul, Finset.sum_add_distrib, List.length_cons]; push_cast; ring

/-- **What a lot tells is its net, and nothing else.** Two lots are told alike by every bill exactly when, mark by mark, they have the same net -/
theorem what_a_lot_tells (hε : 0 < ε) (h : ∀ K, V K = ε * K.card) (F G : List (S → Bool)) : ToldAlike V F G ↔ ∀ p, net F p = net G p := by
  constructor
  · intro t p
    have q := t (fun _ => true) (Function.update (fun _ => true) p false)
    simp only [lot_bill h] at q
    have s : ∀ H : List (S → Bool), (∑ r, net H r * sg true) - ∑ r, net H r * sg (Function.update (fun _ => true) p false r) = 2 * net H p := fun H => by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p]
      · simp [sg]; ring
      · intro r _ ne; simp [ne]
      · simp
    have a := s F; have b := s G
    have : ε * net F p = ε * net G p := by linear_combination q - ε / 2 * a + ε / 2 * b
    exact mul_left_cancel₀ hε.ne' this
  · intro n e e'
    simp only [lot_bill h, n]; ring

/-- **Two ways that cancel leave nothing, and nothing tells how many there were.** Put any number of ways into a lot, each with its reverse. What the lot tells is what it told -/
theorem two_that_cancel (h : ∀ K, V K = ε * K.card) (H F : List (S → Bool)) : ToldAlike V (H.flatMap (fun x => [x, over x]) ++ F) F := by
  have z : ∀ p, net (H.flatMap fun x => [x, over x]) p = 0 := fun p => by
    induction H with
    | nil => simp [net]
    | cons x H ih => rw [List.flatMap_cons, net_append, ih]; cases c : x p <;> simp [net, over, sg, c]
  intro e e'
  simp only [lot_bill h, net_append, z, zero_add]; ring

/-- **The half that is taken off isn't ours to choose.** Ask a question, and ask it with every mark turned over. Half the difference between the two bills is the score: it goes by the net, it adds, and for one way on rings it is ε times how much is alike, less half of all there is -/
theorem the_score (h : ∀ K, V K = ε * K.card) (F G : List (S → Bool)) (e : S → Bool) :
    (lotBill V F e - lotBill V F (over e)) / 2 = ε / 2 * ∑ p, net F p * sg (e p) ∧
    (lotBill V (F ++ G) e - lotBill V (F ++ G) (over e)) / 2 = (lotBill V F e - lotBill V F (over e)) / 2 + (lotBill V G e - lotBill V G (over e)) / 2 ∧
    ∀ x, (lotBill V [x] e - lotBill V [x] (over e)) / 2 = ε * (same x e - Fintype.card S / 2) := by
  have s : ∀ F : List (S → Bool), (lotBill V F e - lotBill V F (over e)) / 2 = ε / 2 * ∑ p, net F p * sg (e p) := fun F => by
    have : ∑ p, net F p * sg (over e p) = - ∑ p, net F p * sg (e p) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun p _ => by simp only [over]; cases e p <;> simp [sg]
    simp only [lot_bill h, this]; ring
  refine ⟨s F, ?_, fun x => ?_⟩
  · rw [s, s, s, ← mul_add, ← Finset.sum_add_distrib]; simp only [net_append, add_mul]
  · have a := lot_bill h [x] e
    have b : lotBill V [x] e = ε * same x e := by simp [lotBill, h, kept_card]
    rw [s]; rw [b] at a; simp at a ⊢; linarith

/-- **So ways can't be counted each on its own.** Let a count go by what a lot tells, never be less than nothing, and take each way by itself and add. Then it is nothing, for every lot. Chances of the everyday kind do add so; and they tell how many ways there were -/
theorem ways_cant_be_counted_apart (h : ∀ K, V K = ε * K.card) (q : List (S → Bool) → ℝ) (told : ∀ F G, ToldAlike V F G → q F = q G) (pos : ∀ F, 0 ≤ q F) (apart : ∀ F G, q (F ++ G) = q F + q G) : ∀ F, q F = 0 := by
  have z : q [] = 0 := by have := apart [] []; simp at this; exact this
  have one : ∀ x, q [x] = 0 := fun x => by
    have a := told _ _ (two_that_cancel h [x] [])
    have b := apart [x] [over x]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at a
    simp only [List.cons_append, List.nil_append] at b
    rw [a, z] at b; linarith [pos [x], pos [over x]]
  intro F
  induction F with
  | nil => exact z
  | cons x F ih => have := apart [x] F; simp only [List.cons_append, List.nil_append] at this; rw [this, one, ih, add_zero]

/-- **What the bills do not give.** They do tell how many ways there were, if one asks for the whole of a bill and not how it changes: a question's bill and its reverse's come together to ε for each mark, for each way -/
theorem the_whole_bill_tells_how_many (h : ∀ K, V K = ε * K.card) (F : List (S → Bool)) (e : S → Bool) : lotBill V F e + lotBill V F (over e) = ε * F.length * Fintype.card S := by
  have : ∑ p, net F p * sg (over e p) = - ∑ p, net F p * sg (e p) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun p _ => by simp only [over]; cases e p <;> simp [sg]
  simp only [lot_bill h, this]; ring

end Forcing
#print axioms Forcing.what_a_lot_tells
#print axioms Forcing.two_that_cancel
#print axioms Forcing.the_score
#print axioms Forcing.ways_cant_be_counted_apart
#print axioms Forcing.the_whole_bill_tells_how_many

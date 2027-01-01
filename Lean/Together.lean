/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Adding

/-!
**The adding joined to the strip.**
That counts add is used in the form of `Adding.lean`, for any marks, and put to the two ways of the occupant.
-/
set_option autoImplicit false
namespace Forcing

section strips
variable {A : Type}

/-- every strip one step on: its first output is the reverse of its second, and its second is its first -/
def onward (x : A × Bool → Bool) : A × Bool → Bool := fun p => if p.2 then x (p.1, false) else !x (p.1, true)

/-- the strips exchanged -/
def exch (σ : A → A) (x : A × Bool → Bool) : A × Bool → Bool := fun p => x (σ p.1, p.2)

/-- exchanged, and one step on -/
def out (σ : A → A) (x : A × Bool → Bool) := onward (exch σ x)
/-- exchanged, and three steps on -/
def back (σ : A → A) (x : A × Bool → Bool) := onward (onward (onward (exch σ x)))

theorem twice_onward (x : A × Bool → Bool) : onward (onward x) = over x := by
  funext ⟨a, b⟩; cases b <;> simp [onward, over]

theorem back_is_over_out (σ : A → A) (x : A × Bool → Bool) : back σ x = over (out σ x) := by
  funext ⟨a, b⟩; cases b <;> simp [back, out, onward, over]

theorem back_out (σ : A → A) (h : ∀ a, σ (σ a) = a) (x : A × Bool → Bool) : back σ (out σ x) = x := by
  funext ⟨a, b⟩; cases b <;> simp [back, out, onward, exch, h]

variable [Fintype A] [DecidableEq A] {V : Finset (A × Bool) → ℝ} {ε : ℝ}

/-- **There and back.** Left alone, or exchanged with one step: then left alone, or exchanged with three. If the four ways are there together, all their bills can tell is the start, twice over. The two that end exchanged cancel. Any number of strips. No rule for adding is put in: it is had from the bills -/
theorem together_it_comes_home (h : ∀ K, V K = ε * K.card) (σ : A → A) (s : ∀ a, σ (σ a) = a) (x : A × Bool → Bool) :
    ToldAlike V [x, out σ x, back σ x, back σ (out σ x)] [x, x] := by
  have n : ∀ p, net [x, out σ x, back σ x, back σ (out σ x)] p = net [x, x] p := fun p => by
    rw [back_out σ s, back_is_over_out]
    simp only [net, over, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    cases out σ x p <;> cases x p <;> norm_num [sg]
  intro e e'; simp only [lot_bill h, n]; simp; ring

/-- **Strips set opposite, left alone or exchanged:** together, the two ways tell nothing at all -/
theorem opposite_together (h : ∀ K, V K = ε * K.card) (σ : A → A) (x : A × Bool → Bool) (o : exch σ x = over x) : ToldAlike V [x, exch σ x] [] := by
  intro e e'
  have n : ∀ p, net [x, exch σ x] p = 0 := fun p => by rw [o]; cases c : x p <;> simp [net, over, sg, c]
  simp only [lot_bill h, n]; simp [net]
end strips

variable {S : Type} [Fintype S] [DecidableEq S] {V : Finset S → ℝ} {ε : ℝ}

/-- **If each way can be asked by itself, everything is told.** Let each way have a question of its own. Then two lots are told alike only if they are the same, way by way. So the net is all there is only where one question is put to all the ways in common -/
theorem asked_one_by_one (hε : 0 < ε) (h : ∀ K, V K = ε * K.card) {k : ℕ} (F G : Fin k → S → Bool) :
    (∀ e e' : Fin k → S → Bool, ∑ i, V (kept (F i) (e i)) - ∑ i, V (kept (F i) (e' i)) = ∑ i, V (kept (G i) (e i)) - ∑ i, V (kept (G i) (e' i))) ↔ F = G := by
  constructor
  · intro t; funext i
    have a : ToldAlike V [F i] [G i] := fun e e' => by
      have q := t (Function.update (fun _ => e') i e) (fun _ => e')
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ n => by simp [n]) (by simp), Finset.sum_eq_single i (fun j _ n => by simp [n]) (by simp)] at q
      simpa [lotBill] using q
    funext p
    have := (what_a_lot_tells hε h _ _).1 a p
    simp only [net, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
    rcases c : F i p with _ | _ <;> rcases d : G i p with _ | _ <;> rw [c, d] at this <;> first | rfl | (exfalso; norm_num [sg] at this)
  · rintro rfl _ _; rfl

/-- **The adding does not say that both ways are there.** Let just one way happen each time, any of the lot, and add the bills up over the times. What that tells is what the lot tells. So bills alone, added up, can't tell a toss from both together -/
theorem a_toss_adds_too (F : List (S → Bool)) (e e' : S → Bool) : (F.map fun x => lotBill V [x] e - lotBill V [x] e').sum = lotBill V F e - lotBill V F e' := by
  induction F with
  | nil => simp [lotBill]
  | cons x F ih => rw [List.map_cons, List.sum_cons, ih]; simp [lotBill]; ring

end Forcing
#print axioms Forcing.together_it_comes_home
#print axioms Forcing.opposite_together
#print axioms Forcing.asked_one_by_one
#print axioms Forcing.a_toss_adds_too

/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import AnyOtherQuestion

/- Separate normalized shares from total rates. Works on every existing Question.
In particular take Q := A.asked. No new physical device is asserted. -/
namespace Minimal.Stages.Own.Rates
open Simple (turn)
variable {n : ℕ} {O : Type} [Fintype O] (Q : Question n O)

noncomputable def T (X : List (Place n)) := ∑ o, (Q.answer o).often X
noncomputable def alt (X : List (Place n)) (o : O) := T Q X * (Q.answer o).often X

theorem alt_total (X : List (Place n)) : ∑ o, alt Q X o = T Q X ^ 2 := by
  simp only [alt,← Finset.mul_sum,T,pow_two]

theorem unchanged (X : List (Place n)) (o : O) :
    alt Q X o / (∑ a, alt Q X a) = (Q.answer o).often X / T Q X := by
  rw [alt_total,alt]
  by_cases e : T Q X = 0
  · simp [e]
  · field_simp

theorem same_checks :
    (∀ X o, 0 ≤ alt Q X o) ∧
    (∀ X Y, X.Perm Y → alt Q X = alt Q Y) ∧
    (∀ X s x, alt Q (X ++ [(s,x),(s,turn (turn x))]) = alt Q X) ∧
    (∀ X, alt Q (allOn X) = alt Q X) ∧
    (∀ s X, ∑ o, alt Q (oneOn s X) o = ∑ o, alt Q X o) ∧
    (∀ s t X, ∑ o, alt Q (swapped s t X) o = ∑ o, alt Q X o) ∧
    (∀ o, alt Q [] o = 0) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro X o
    exact mul_nonneg (Finset.sum_nonneg fun a _ => (Q.answer a).least X) ((Q.answer o).least X)
  · intro X Y h; funext o
    simp only [alt,T,fun a => (Q.answer a).order X Y h]
  · intro X s x; funext o
    simp only [alt,T,fun a => (Q.answer a).cancel X s x]
  · intro X; funext o
    simp only [alt,T,fun a => (Q.answer a).relational X]
  · intro s X
    rw [alt_total,alt_total,T,T,Q.stepped s X]
  · intro s t X
    rw [alt_total,alt_total,T,T,Q.exchanged s t X]
  · intro o; simp [alt,(Q.answer o).nothing]

theorem multiples (a : Count n) (m : Place n) :
    a.often ([m] ++ [m]) = 4 * a.often [m] ∧
    a.often ([m] ++ [m] ++ [m]) = 9 * a.often [m] := by
  obtain ⟨s,x⟩ := m
  have p := a.alone s x
  unfold Count.pair Count.both at p
  have e := a.pairs [(s,x)] [(s,x)] [(s,x)]
  rw [a.nothing] at e
  constructor <;> linarith only [p,e]

theorem failure (m : Place n) (o : O) (p : 0 < (Q.answer o).often [m]) :
    alt Q ([m] ++ [m] ++ [m]) o + alt Q [m] o + alt Q [m] o + alt Q [m] o ≠
      alt Q ([m] ++ [m]) o + alt Q ([m] ++ [m]) o + alt Q ([m] ++ [m]) o + alt Q [] o := by
  have pos : 0 < T Q [m] := Finset.sum_pos' (fun a _ => (Q.answer a).least [m]) ⟨o,Finset.mem_univ _,p⟩
  have h2 : T Q ([m] ++ [m]) = 4 * T Q [m] := by
    unfold T; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (multiples (Q.answer a).toCount m).1
  have h3 : T Q ([m] ++ [m] ++ [m]) = 9 * T Q [m] := by
    unfold T; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (multiples (Q.answer a).toCount m).2
  obtain ⟨d,t⟩ := multiples (Q.answer o).toCount m
  simp only [alt,h2,h3,d,t,(Q.answer o).nothing,mul_zero]
  nlinarith only [mul_pos pos p]

#print axioms unchanged
#print axioms same_checks
#print axioms failure
end Minimal.Stages.Own.Rates

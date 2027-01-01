/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language model Claude (Anthropic) under the author's direction.
-/
import Paper50Statement

/-! Claim 4(e): a machine of two strips with only two moves. One steps strip 1 and exchanges the strips,
the other steps strip 1 twice. It satisfies the four conditions, and no sequence of its moves changes
one element and no more in every state. -/

set_option autoImplicit false
open Matrix
namespace Paper50.Bridge.Two

def odd (x : Config 2) : Config 2 := (Function.update x 0 (next (x 0))) ∘ Equiv.swap 0 1
def even (x : Config 2) : Config 2 := Function.update x 0 (next (next (x 0)))

@[reducible] def twoMoves : Machine (Fin 2 × Bool) where
  Internal := Config 2
  read x j := if j.2 then (x j.1).2 else (x j.1).1
  Move := Bool
  act m x := if m then odd x else even x

theorem reversible : twoMoves.Reversibility := by
  have h : ∀ (m : Bool) (x y : Config 2), (Finset.univ.filter fun j => twoMoves.read (twoMoves.act m x) j = twoMoves.read (twoMoves.act m y) j).card =
      (Finset.univ.filter fun j => twoMoves.read x j = twoMoves.read y j).card := by decide +kernel
  exact h

theorem reached : twoMoves.Reachability := by
  have h : ∀ (x : Config 2) (o : Fin 2 × Bool → Bool), ∃ i : Fin 8, ∃ j : Fin 2,
      ∀ k, twoMoves.read (twoMoves.run (List.replicate j.val false ++ List.replicate i.val true) x) k = o k := by decide +kernel
  refine ⟨⟨fun _ => (true, true)⟩, fun x o => ?_⟩
  obtain ⟨i, j, h⟩ := h x o
  exact ⟨_, funext h⟩

theorem common : twoMoves.CommonOperation := by
  refine ⟨[true, true], ?_, ?_, ?_⟩
  · have h : ∀ (m : Bool) (x : Config 2), twoMoves.read (twoMoves.run ([true, true] : List Bool) (twoMoves.act m x)) = twoMoves.read (twoMoves.act m (twoMoves.run ([true, true] : List Bool) x)) := by decide +kernel
    exact h
  · intro h; exact absurd (congrFun (h fun _ => (false, false)) (0, false)) (by decide)
  · intro h; exact absurd (h (fun _ => (false, false)) (0, true)) (by decide)

/-- every sequence of its moves does one of sixteen things -/
theorem sixteen (w : List Bool) : ∃ i : Fin 8, ∃ j : Fin 2, ∀ x : Config 2, twoMoves.run w x = odd^[i.val] (even^[j.val] x) := by
  induction w with
  | nil => exact ⟨0, 0, fun x => rfl⟩
  | cons m w ih =>
    obtain ⟨i, j, h⟩ := ih
    have k : ∀ (i : Fin 8) (j : Fin 2) (m : Bool), ∃ i' : Fin 8, ∃ j' : Fin 2, ∀ x : Config 2,
        odd^[i.val] (even^[j.val] (twoMoves.act m x)) = odd^[i'.val] (even^[j'.val] x) := by decide +kernel
    obtain ⟨i', j', h'⟩ := k i j m
    exact ⟨i', j', fun x => (h (twoMoves.act m x)).trans (h' x)⟩

theorem never_one (w : List Bool) : ¬ ∀ x : Config 2, (Finset.univ.filter fun j => twoMoves.read (twoMoves.run w x) j ≠ twoMoves.read x j).card = 1 := by
  obtain ⟨i, j, h⟩ := sixteen w
  have k : ∀ (i : Fin 8) (j : Fin 2), ¬ ∀ x : Config 2, (Finset.univ.filter fun l => twoMoves.read (odd^[i.val] (even^[j.val] x)) l ≠ twoMoves.read x l).card = 1 := by decide +kernel
  exact fun a => k i j fun x => by rw [← h]; exact a x

theorem one_comparison : twoMoves.UniqueComparison := by
  intro A sym h
  have s : ∀ i j, A j i = A i j := fun i j => congrFun (congrFun sym i) j
  let c (a b c d : Bool) : Config 2 := fun r => if r = 0 then (a, b) else (c, d)
  have e := fun m x y => h m x y
  have b1 := e false (c true true true true) (c true true true true)
  have b2 := e false (c true true true true) (c true true true false)
  have b3 := e false (c true true true true) (c true false true true)
  have b4 := e false (c true true true true) (c true false true false)
  have b5 := e false (c true false true true) (c true true true true)
  have a1 := e true (c true true true true) (c true true true true)
  have a2 := e true (c true true true true) (c true false true true)
  have a3 := e true (c true true true true) (c true true true false)
  have a4 := e true (c true true true true) (c false true true true)
  have a5 := e true (c true true true true) (c true true false true)
  have a6 := e true (c true false true true) (c true false true true)
  have a7 := e true (c true true true false) (c true true true false)
  have a8 := e true (c true false true true) (c true true true false)
  clear h e
  simp [odd, even, c, next, Fintype.sum_prod_type, Fin.sum_univ_two, s (0, false) (0, true), s (0, false) (1, false), s (0, false) (1, true), s (0, true) (1, false), s (0, true) (1, true), s (1, false) (1, true)] at a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5
  refine ⟨A (0, false) (0, false), ?_⟩
  have o1 : A (0, false) (0, true) = 0 := by linarith
  have o2 : A (0, false) (1, false) = 0 := by linarith
  have o3 : A (0, false) (1, true) = 0 := by linarith
  have o4 : A (0, true) (1, false) = 0 := by linarith
  have o5 : A (0, true) (1, true) = 0 := by linarith
  have o6 : A (1, false) (1, true) = 0 := by linarith
  have d1 : A (0, true) (0, true) = A (0, false) (0, false) := by linarith
  have d2 : A (1, false) (1, false) = A (0, false) (0, false) := by linarith
  have d3 : A (1, true) (1, true) = A (0, false) (0, false) := by linarith
  ext ⟨a, p⟩ ⟨b, q⟩
  fin_cases a <;> fin_cases b <;> cases p <;> cases q <;>
    simp [Matrix.smul_apply, one_apply, o1, o2, o3, o4, o5, o6, d1, d2, d3, s (0, false) (0, true), s (0, false) (1, false), s (0, false) (1, true), s (0, true) (1, false), s (0, true) (1, true), s (1, false) (1, true)]

/-- No sequence of its moves steps one strip and leaves the other as it is, and none only exchanges the two. -/
theorem no_step_no_exchange (w : List Bool) :
    (∀ a, ¬ ∀ x : Config 2, twoMoves.run w x = Function.update x a (next (x a))) ∧ ¬ ∀ x : Config 2, twoMoves.run w x = x ∘ Equiv.swap 0 1 := by
  obtain ⟨i, j, h⟩ := sixteen w
  have k : ∀ (i : Fin 8) (j : Fin 2), (∀ a, ¬ ∀ x : Config 2, odd^[i.val] (even^[j.val] x) = Function.update x a (next (x a))) ∧
      ¬ ∀ x : Config 2, odd^[i.val] (even^[j.val] x) = x ∘ Equiv.swap 0 1 := by decide +kernel
  exact ⟨fun a c => (k i j).1 a fun x => by rw [← h]; exact c x, fun c => (k i j).2 fun x => by rw [← h]; exact c x⟩

/-- **The conditions do not determine the single moves.** The machine satisfies all four, and no sequence of its moves is a step of one strip or an exchange. -/
theorem two_moves : (twoMoves.Reversibility ∧ twoMoves.Reachability ∧ twoMoves.UniqueComparison ∧ twoMoves.CommonOperation) ∧
    ∀ w : List Bool, (∀ a, ¬ ∀ x : Config 2, twoMoves.run w x = Function.update x a (next (x a))) ∧ ¬ ∀ x : Config 2, twoMoves.run w x = x ∘ Equiv.swap 0 1 :=
  ⟨⟨reversible, reached, one_comparison, common⟩, no_step_no_exchange⟩

/-- The four conditions do not fix the single operations. -/
theorem moves_not_fixed : ∃ C : Machine (Fin 2 × Bool), C.Reversibility ∧ C.Reachability ∧ C.UniqueComparison ∧
    C.CommonOperation ∧ ∀ w, ¬ ∀ x, (Finset.univ.filter fun j => C.read (C.run w x) j ≠ C.read x j).card = 1 :=
  ⟨twoMoves, reversible, reached, one_comparison, common, never_one⟩

end Paper50.Bridge.Two

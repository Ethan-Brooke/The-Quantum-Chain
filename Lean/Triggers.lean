/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import WithoutPairs

/-!
# The triggers of the pointer apparatus keep the rule of pairs

The construction is that of the paper's pointer apparatus. After the operation, an answer is a group of strips. Take every two moments of the list, in both orders, each with itself as well. Where both are at one strip of the group, count the bits in which they agree, less those in which they differ. That is how many triggers the answer has.

*Domain:* every list of moments, of any length. *Scale:* one trigger is one case, on the same scale for every list. The number of triggers isn't bounded: it grows with the list.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val)
variable {n : ℕ}

/-- agreeing bits less differing bits, of two moments that are at one strip of the group -/
def meets (G : Finset (Fin n)) (m k : Place n) : ℝ := if m.1 = k.1 ∧ m.1 ∈ G then (if m.2.1 = k.2.1 then 1 else -1) + (if m.2.2 = k.2.2 then 1 else -1) else 0
/-- the triggers of an answer -/
def triggers (G : Finset (Fin n)) (F : List (Place n)) : ℝ := (F.map fun m => (F.map (meets G m)).sum).sum

theorem meets_comm (G : Finset (Fin n)) (m k : Place n) : meets G m k = meets G k m := by
  unfold meets
  by_cases h : m.1 = k.1
  · simp only [h, true_and, eq_comm]
  · simp [h, Ne.symm h]

/-- so much for each moment, and so much for each two of them -/
theorem triggers_are (G : Finset (Fin n)) (F : List (Place n)) : triggers G F = Pairs.told (fun m => meets G m m) (fun m k => 2 * meets G m k) F := by
  induction F with
  | nil => rfl
  | cons m F ih =>
    rw [Pairs.told, ← ih]
    have a : (F.map fun k => 2 * meets G m k).sum = 2 * (F.map (meets G m)).sum := List.sum_map_mul_left _ _ _
    have b : (F.map fun k => ((m :: F).map (meets G k)).sum) = F.map fun k => meets G m k + (F.map (meets G k)).sum := List.map_congr_left fun k _ => by rw [List.map_cons, List.sum_cons, meets_comm]
    unfold triggers; rw [List.map_cons, List.sum_cons, b, List.sum_map_add, List.map_cons, List.sum_cons, a]; ring

/-- **The triggers keep the rule of pairs,** for every list of moments and on one scale -/
theorem triggers_in_pairs (G : Finset (Fin n)) : Pairs.InTwos (triggers G) := by
  rw [show triggers G = Pairs.told (fun m => meets G m m) (fun m k => 2 * meets G m k) from funext (triggers_are G)]
  exact Pairs.pairs_only _ _ fun m k => by rw [meets_comm]

/-- **and there are as many as the square of what the group's strips come to** -/
theorem triggers_square (G : Finset (Fin n)) (F : List (Place n)) : triggers G F = ∑ a ∈ G, normSq (comes F a) := by
  have at_ : ∀ (a : Fin n) (F : List (Place n)), comes F a = (F.map fun m => if m.1 = a then val m.2 else 0).sum := fun a F => by
    induction F with
    | nil => rfl
    | cons m F ih => rw [comes_cons, Pi.add_apply, ih, List.map_cons, List.sum_cons]; congr 1; by_cases h : m.1 = a
                     · subst h; simp
                     · simp [h, Ne.symm h]
  have one : ∀ (x : Bool × Bool) (y : Bool × Bool), (star (val x) * val y).re = (if x.1 = y.1 then 1 else -1) + (if x.2 = y.2 then 1 else -1) := by
    rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [val] <;> norm_num
  have cross : ∀ (m : Place n) (H : List (Place n)), (H.map (meets G m)).sum = ∑ a ∈ G, (star (if m.1 = a then val m.2 else 0) * comes H a).re := fun m H => by
    induction H with
    | nil => simp [comes]
    | cons k H ih =>
      rw [List.map_cons, List.sum_cons, ih]
      · have : meets G m k = ∑ a ∈ G, (star (if m.1 = a then val m.2 else 0) * (if k.1 = a then val k.2 else 0)).re := by
          unfold meets
          by_cases h : m.1 ∈ G
          · rw [Finset.sum_eq_single m.1 (fun a _ ne => by simp [Ne.symm ne]) (fun q => absurd h q)]
            by_cases e : m.1 = k.1
            · rw [if_pos ⟨e, h⟩, if_pos rfl, if_pos e.symm, one]
            · rw [if_neg fun q => e q.1, if_neg (Ne.symm e)]; simp
          · rw [if_neg fun q => h q.2]
            exact (Finset.sum_eq_zero fun a ha => by rw [if_neg (show m.1 ≠ a from fun q => h (by rw [q]; exact ha))]; simp).symm
        rw [this, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [at_ a (k :: H), List.map_cons, List.sum_cons, ← at_, mul_add, add_re]
  have go : ∀ (E H : List (Place n)), (E.map fun m => (H.map (meets G m)).sum).sum = ∑ a ∈ G, (star (comes E a) * comes H a).re := fun E H => by
    induction E with
    | nil => simp [comes]
    | cons m E ih =>
      rw [List.map_cons, List.sum_cons, ih, cross, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [at_ a (m :: E), List.map_cons, List.sum_cons, ← at_, star_add, add_mul, add_re]
  rw [triggers, go]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.star_def, ← normSq_eq_conj_mul_self, ofReal_re]

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.triggers_in_pairs
#print axioms Minimal.Stages.Own.triggers_square

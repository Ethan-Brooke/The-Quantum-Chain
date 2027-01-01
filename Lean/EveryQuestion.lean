/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import NoTraces
import WhoAsks
import PaperWhere

/-!
**Every question, if the run leaves no trace.**
A question is asked like this. The system is given some strips more, where it hasn't been. Something is done that can be run back, all of it together. Then one looks where the system is, and to each strip there belongs an answer.
That is how another system of strips asks: it stands ready at one of its places, the two do something together, and the answer is the place where the one that asks is found (`NoTrace.whoever_asks`).
Then every question has quantum theory's form, for any number of strips (`NoTrace.every_question`), and of `D` runs no question names more than `n` right in all (`NoTrace.no_question_does_better`).
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two.Traces
open Simple (turn val)
variable {n : ℕ}

/-! ## Every question -/

variable {m : ℕ} {O : Type} [DecidableEq O] [Fintype O]

/-- by the squares, how often an answer comes is its weight, over all the weights -/
theorem share_of_squares (A : Asking n m O) (x : Runs n) (o : O) : A.share shares x o = A.weight (fun a => comesTo (x a)) o / ∑ o, A.weight (fun a => comesTo (x a)) o := by
  have w : ∀ o, A.share shares x o = A.weight (fun a => comesTo (x a)) o / ∑ s, normSq (sums A.doings (spread m fun a => comesTo (x a)) s) := fun o => by
    unfold Asking.share Asking.weight shares
    simp only [comesTo_done]; rw [Finset.sum_div]
  rw [w]; congr 1
  unfold Asking.weight
  exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := A.answer) (fun _ _ => Finset.mem_univ _) fun s => normSq (sums A.doings (spread m fun a => comesTo (x a)) s)).symm

/-- the moments of a run, one after another -/
def oneList (x : Runs n) : List (Place n) := (List.finRange n).flatMap fun a => (x a).map fun m => (a, m)
theorem oneList_comes (x : Runs n) : comes (oneList x) = fun a => comesTo (x a) := by
  have two : ∀ (L : List (Fin n)), comes (L.flatMap fun a => (x a).map fun m => ((a, m) : Place n)) = (L.map fun a => (Pi.single a (comesTo (x a)) : Fin n → ℂ)).sum := fun L => by
    induction L with
    | nil => simp [comes]
    | cons a L ih =>
      rw [List.flatMap_cons, comes_two, ih, List.map_cons, List.sum_cons]; congr 1
      generalize x a = l
      induction l with
      | nil => simp [comes, comesTo]
      | cons m l ih' =>
        rw [List.map_cons, comes_cons, ih', ← Pi.single_add]; simp [comesTo]
  unfold oneList; rw [two, ← Fin.sum_univ_def]
  funext a; simp [Finset.sum_apply, Pi.single_apply]

/-- **every question that comes down to where it's found has quantum theory's form,** for any number of strips -/
theorem NoTrace.every_question {s : ∀ n, Runs n → Fin n → ℝ} (h : NoTrace s) (A : Asking n m O) :
    ∃ (B : O → Matrix (Fin n) (Fin n) ℂ) (c : ℝ), ∑ o, (B o)ᴴ * B o = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
      ∀ x : Runs n, NotAll x → ∀ o, A.share (s (n + m)) x o = (star (fun a => comesTo (x a)) ⬝ᵥ ((B o)ᴴ * B o) *ᵥ fun a => comesTo (x a)).re / ∑ o, (star (fun a => comesTo (x a)) ⬝ᵥ ((B o)ᴴ * B o) *ᵥ fun a => comesTo (x a)).re := by
  obtain ⟨B, ⟨c, hc⟩, hB⟩ := A.asked.quantum_theorys_form
  refine ⟨B, c, hc, fun x x0 o => ?_⟩
  have sp : NotAll (withSpare m x) := by
    obtain ⟨a, ha⟩ := x0; exact ⟨Fin.castAdd m a, by rw [comesTo_spare]; simpa [spread] using ha⟩
  have sh : A.share (s (n + m)) x o = A.share shares x o := Finset.sum_congr rfl fun i _ => h.the_squares (still_there A.lossless sp) i
  have wt : ∀ o, A.weight (fun a => comesTo (x a)) o = (star (fun a => comesTo (x a)) ⬝ᵥ ((B o)ᴴ * B o) *ᵥ fun a => comesTo (x a)).re := fun o => by
    have := hB o (oneList x); change A.weight (comes (oneList x)) o = _ at this; rw [oneList_comes] at this; exact this
  rw [sh, share_of_squares]; simp only [wt]

/-- **Whoever asks.** Another occupant stands ready at its place 0, for every run. The two do together something that can be run back. The answer is the place where the one that asks is found. Then to each answer there is a matrix, their squares make a number in all, and the answer comes as often as the matrix says -/
theorem NoTrace.whoever_asks {s : ∀ n, Runs n → Fin n → ℝ} (h : NoTrace s) {b : ℕ} (F : List (Doing (n * (b + 1)))) (back : NothingLost F) :
    ∃ (B : Fin (b + 1) → Matrix (Fin n) (Fin n) ℂ) (c : ℝ), ∑ j, (B j)ᴴ * B j = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
      ∀ x : Runs n, NotAll x → ∀ j, atSecond (s (n * (b + 1))) (allOf F (Two.beside 0 x)) j =
        (star (fun a => comesTo (x a)) ⬝ᵥ ((B j)ᴴ * B j) *ᵥ fun a => comesTo (x a)).re / ∑ j, (star (fun a => comesTo (x a)) ⬝ᵥ ((B j)ᴴ * B j) *ᵥ fun a => comesTo (x a)).re := by
  obtain ⟨A, hA⟩ := Ask.whatever_asks (n := n) F back
  obtain ⟨B, c, hc, hB⟩ := the_squares_leave_none.every_question A
  refine ⟨B, c, hc, fun x x0 j => ?_⟩
  have live : NotAll (allOf F (Two.beside (b := b + 1) 0 x)) := by
    refine still_there back ?_
    obtain ⟨a, ha⟩ := x0; exact ⟨Two.two a 0, by simpa [Two.beside] using ha⟩
  have one : atSecond (s (n * (b + 1))) (allOf F (Two.beside 0 x)) j = atSecond shares (allOf F (Two.beside 0 x)) j := Finset.sum_congr rfl fun i _ => h.the_squares live _
  have named : (fun (y : Runs (n + n * b)) (i : Fin (n + n * b)) => shares (fun t => y ((Ask.laidOut n b).symm t)) (Ask.laidOut n b i)) = shares := by
    funext y i; unfold shares; simp only [Equiv.symm_apply_apply]; congr 1
    exact Equiv.sum_comp (Ask.laidOut n b).symm fun t => normSq (comesTo (y t))
  rw [one, hA shares x j, named]
  exact hB x x0 j

/-- **of `D` runs no question names more than `n` right in all** -/
theorem NoTrace.no_question_does_better {s : ∀ n, Runs n → Fin n → ℝ} (h : NoTrace s) (A : Asking n m O) {D : Type} [Fintype D] [DecidableEq D] (run : D → Runs n) (there : ∀ d, NotAll (run d)) (guess : O → D) :
    ∑ d, ∑ o with guess o = d, A.share (s (n + m)) (run d) o ≤ n := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_)) (A.no_such_way_does_better (fun d => oneList (run d)) guess)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun o _ => ?_
  have sp : NotAll (withSpare m (run d)) := by
    obtain ⟨a, ha⟩ := there d; exact ⟨Fin.castAdd m a, by rw [comesTo_spare]; simpa [spread] using ha⟩
  have sh : A.share (s (n + m)) (run d) o = A.share shares (run d) o := Finset.sum_congr rfl fun i _ => h.the_squares (still_there A.lossless sp) i
  rw [sh, share_of_squares, ← oneList_comes]; rfl
end Minimal.Stages.Own.Two.Traces
#print axioms Minimal.Stages.Own.Two.Traces.NoTrace.every_question
#print axioms Minimal.Stages.Own.Two.Traces.NoTrace.whoever_asks
#print axioms Minimal.Stages.Own.Two.Traces.NoTrace.no_question_does_better

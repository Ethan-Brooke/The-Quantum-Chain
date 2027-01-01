/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import NoTraces
import TryAfterTryFour

/-!
**In the long run.** That a run leaves no trace is said here of tries, one after another, and of how often each strip has been found so far. *As often* means that the difference goes to nought.
That how often it's found settles is not put in, and no case of any apparatus is counted.
1. Each strip is found as often as its square, for any number of strips (`in_the_long_run`).
2. So many fresh copies, each made by itself, are found in any order of answers as often as the squares, multiplied (`copies`). So with copies the last answers tell nothing of the next.
3. If a system that leaves no trace, and comes to as much at each of its places, says in what order the pointer tries, each case comes equally often (`each_case_equally_often`), and each outcome as often as its part of the cases (`the_pointer`). There, what the article assumed of the pointer is a result.
-/
set_option autoImplicit false
open Matrix Complex Filter Topology

namespace Minimal.Stages.Own.Two.Traces
open Simple (turn val)
open Minimal.Stages.Own.Two.Often
open _root_.Minimal.Stages.Own.Two.Order (among among_left)
variable {n : ℕ}

/-- **the run leaves no trace, said of tries.** `W.found x hx j` is the strip where the run `x` is found at the try `j` -/
structure NoTraceInTries (W : Often.World) : Prop where
  /-- a strip where it hasn't been makes no difference, and nor does what the strips are called -/
  same : ∀ {n N : ℕ} (e : Fin n ↪ Fin N) (x : Runs n) (hx : NotAll x) (hy : NotAll (among e x)) c, AsOften (Often.part (W.found _ hy) (e c)) (Often.part (W.found x hx) c)
  /-- nothing keeps a trace of how many times it went round -/
  round : ∀ {n : ℕ} (x : Runs n) (i : Fin n) (hx : NotAll x) (hy : NotAll (Function.update x i (x i ++ cycle))), x i ≠ [] → ∀ c, AsOften (Often.part (W.found _ hy) c) (Often.part (W.found x hx) c)
  /-- nothing keeps a trace, at this strip, of what's done among the others -/
  elsewhere : ∀ {n : ℕ} (F : List (Doing n)) c, NothingLost F → LeftAlone F c → ∀ (x : Runs n) (hx : NotAll x) (hy : NotAll (allOf F x)), AsOften (Often.part (W.found _ hy) c) (Often.part (W.found x hx) c)

theorem NoTraceInTries.along {W : Often.World} (h : NoTraceInTries W) {V : Ultrafilter ℕ} (le : (V : Filter ℕ) ≤ atTop) : NoTrace fun n => Often.table W V (n := n) := by
  refine ⟨fun n x x0 => ?_, fun {n N} e x x0 c => ?_, fun n y i y0 hi => ?_, fun n F c lost hc x x0 => ?_⟩
  · rw [Often.table_is W V x0]; exact along_one le _
  · rw [Often.table_is W V x0, table_is W V (among_left e x0)]; exact along_same le (h.same e x x0 _ c)
  · have hy : NotAll (Function.update y i (y i ++ cycle)) := by
      obtain ⟨k, hk⟩ := y0; refine ⟨k, ?_⟩
      by_cases e : k = i
      · subst e; rwa [Function.update_self, comesTo_two, comesTo_cycle, add_zero]
      · rwa [Function.update_of_ne e]
    rw [Often.table_is W V y0, table_is W V hy]; exact funext fun c => along_same le (h.round y i y0 hy hi c)
  · rw [Often.table_is W V x0, table_is W V (still_there lost x0)]; exact along_same le (h.elsewhere F c lost hc x x0 _)

/-- **In the long run each strip is found as often as its square,** for any number of strips. That it settles is a result -/
theorem in_the_long_run {W : Often.World} (h : NoTraceInTries W) (x : Runs n) (hx : NotAll x) (c : Fin n) : Tendsto (Often.part (W.found x hx) c) atTop (𝓝 (shares x c)) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun V le => ?_
  have := (h.along le).the_squares hx c
  simp only [table_is W V hx] at this
  rw [← this]; exact Often.along_is V _ c

/-- **Copies, each made by itself.** `k` of them together are one run, with the numbers of each multiplied. Then any order of answers comes as often as the squares, multiplied -/
theorem copies {W : Often.World} (h : NoTraceInTries W) {k : ℕ} {x : Runs n} {y : Runs (n ^ k)} (each : EachForItself k x y) (hy : NotAll y) (p : Fin k → Fin n) :
    Tendsto (Often.part (W.found y hy) (finFunctionFinEquiv p)) atTop (𝓝 (∏ j, shares x (p j))) := by
  rw [← shares_together each p]; exact in_the_long_run h y hy _

/-- **A system that leaves no trace, and comes to as much at each of its places, is a fair die** -/
theorem each_case_equally_often {W : Often.World} (h : NoTraceInTries W) (x : Runs n) (hx : NotAll x) (alike : ∀ i j, normSq (comesTo (x i)) = normSq (comesTo (x j))) (c : Fin n) : Tendsto (Often.part (W.found x hx) c) atTop (𝓝 (1 / n)) := by
  have := in_the_long_run h x hx c
  have e : shares x c = 1 / n := by
    have ne : normSq (comesTo (x c)) ≠ 0 := fun e => by obtain ⟨i, hi⟩ := hx; exact hi (normSq_eq_zero.1 ((alike i c).trans e))
    unfold shares; rw [Finset.sum_congr rfl fun i _ => alike i c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  rwa [e] at this

/-- **The pointer, its order set by such a die.** Let each of `n` cases settle an outcome, and let such a die say each time which case it is. Then each outcome comes as often as its part of the cases. Nothing is put in of how often the cases come -/
theorem the_pointer {W : Often.World} (h : NoTraceInTries W) {O : Type} [DecidableEq O] (settles : Fin n → O) (x : Runs n) (hx : NotAll x) (alike : ∀ i j, normSq (comesTo (x i)) = normSq (comesTo (x j))) (o : O) :
    Tendsto (Often.part (fun j => settles (W.found x hx j)) o) atTop (𝓝 (((Finset.univ.filter fun i => settles i = o).card : ℝ) / n)) := by
  have sum : ∀ M, Often.part (fun j => settles (W.found x hx j)) o M = ∑ k : {i // settles i = o}, Often.part (W.found x hx) k.1 M := fun M =>
    far_sum (Q := fun (k : {i // settles i = o}) j => W.found x hx j = k.1) (fun j => ⟨fun e => ⟨⟨_, e⟩, rfl⟩, fun ⟨k, e⟩ => (congrArg settles e).trans k.2⟩) (fun j k k' a b => Subtype.ext (a.symm.trans b)) M
  rw [show Often.part (fun j => settles (W.found x hx j)) o = _ from funext sum]
  have := tendsto_finsetSum (Finset.univ : Finset {i // settles i = o}) fun k _ => each_case_equally_often h x hx alike k.1
  convert this using 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_subtype, nsmul_eq_mul]; ring

/-- **Conversely, where the shares go to the squares, no trace is left** -/
theorem if_the_squares {W : Often.World} (h : ∀ {n : ℕ} (x : Runs n) (hx : NotAll x) c, Tendsto (Often.part (W.found x hx) c) atTop (𝓝 (shares x c))) : NoTraceInTries W := by
  have r := the_squares_leave_none
  refine ⟨fun {n N} e x hx hy c => ?_, fun {n} x i hx hy hi c => ?_, fun {n} F c lost hc x hx hy => ?_⟩
  · refine both_to (h _ hy _) ?_
    rw [show shares (among e x) (e c) = shares x c from r.same e x hx c]; exact h x hx c
  · refine both_to (h _ hy c) ?_
    rw [show shares (Function.update x i (x i ++ cycle)) c = shares x c from congrFun (r.round n x i hx hi) c]; exact h x hx c
  · refine both_to (h _ hy c) ?_
    rw [show shares (allOf F x) c = shares x c from r.elsewhere n F c lost hc x hx]; exact h x hx c

/-- **What this doesn't give.** A clock that goes round its cases in order leaves no trace in this sense, and there the last answer can tell the next. So for one device used again and again, this says nothing of one try after another (`but_not_two_tries`) -/
theorem a_clock_keeps_it_too : NoTraceInTries clock := if_the_squares fun x hx c => clock_ends x hx c
end Minimal.Stages.Own.Two.Traces
#print axioms Minimal.Stages.Own.Two.Traces.in_the_long_run
#print axioms Minimal.Stages.Own.Two.Traces.copies
#print axioms Minimal.Stages.Own.Two.Traces.each_case_equally_often
#print axioms Minimal.Stages.Own.Two.Traces.the_pointer
#print axioms Minimal.Stages.Own.Two.Traces.a_clock_keeps_it_too

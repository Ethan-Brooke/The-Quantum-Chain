/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import TheFoundation
import TryAfterTry

/-!
# The successive trials of one occupant repeat

Paper 50 obtains the statistics of many trials from a condition: that the trials behave like systems that are prepared
apart (`TriesTogether`). This file shows that the condition is not a consequence of the foundation.

* `periodic_visits`: let a condition on the state of the occupant be fixed, and list all times at which it holds. The states
  at these times repeat with a period.
* `no_period`: under the squares, trials that satisfy `TriesTogether` do not repeat with a period. This is proved for runs on
  at least four strips, of which two have a positive share.
* `visits_are_not_independent`: let the outcomes for the run `twoAlike` of Paper 50 be a fixed reading of all visits of one
  occupant to a fixed set of states. Then the square shares and `TriesTogether` cannot hold together.

That the outcomes are obtained by such a reading, and that they have the square shares, are hypotheses of this theorem. They
are not part of `AsWritten`. The theorem does not exclude that each finite test is satisfied by some occupant, or by another
way of reading.

The theorems were stated and proved by a second session of this project.
-/

set_option autoImplicit false
open Filter Topology
open Paper50.InMarks
open Minimal.Stages.Own (shares)
open Minimal.Stages.Own.Two.Often

namespace RepeatedTrials

/-- **The successive visits repeat.** `hit` is a fixed condition on the state, and `t` lists all times at which it holds.
There is a number `d` such that the state at each visit is the state `d` visits later. Independence and probability are not
assumed. -/
theorem periodic_visits {O : Occupant} (W : AsWritten O) (hit : O.X → Prop)
    (t : ℕ → ℕ) (inc : StrictMono t)
    (all : ∀ s, hit (at_time O.step O.start s) ↔ ∃ j, t j = s) :
    ∃ d : ℕ, 0 < d ∧ ∀ j, at_time O.step O.start (t (j+d)) = at_time O.step O.start (t j) := by
  let z := at_time O.step O.start
  have shift (i j : ℕ) (e : z (t i) = z (t j)) (k : ℕ) :
      z (t i + k) = z (t j + k) := by
    change O.step^[t i + k] O.start = O.step^[t j + k] O.start
    rw [Nat.add_comm (t i), Nat.add_comm (t j), Function.iterate_add_apply, Function.iterate_add_apply]
    exact congrArg (O.step^[k]) e
  have next_le (i j : ℕ) (e : z (t i) = z (t j)) :
      t (j+1) - t j ≤ t (i+1) - t i := by
    have lt : t i < t (i+1) := inc (Nat.lt_succ_self i)
    have h : hit (z (t (i+1))) := (all _).2 ⟨i+1,rfl⟩
    have eq := shift i j e (t (i+1) - t i)
    rw [Nat.add_sub_of_le lt.le] at eq
    rw [eq] at h
    obtain ⟨l,hl⟩ := (all _).1 h
    have jl : j < l := inc.lt_iff_lt.mp (by omega)
    have := inc.monotone (show j+1 ≤ l from jl)
    omega
  obtain ⟨s,hs,es⟩ := W.every (z (t 0)) (t 0 + 1)
  have h : hit (z (t 0)) := (all _).2 ⟨0,rfl⟩
  obtain ⟨d,hd⟩ := (all s).1 (es.symm ▸ h)
  subst s
  refine ⟨d, inc.lt_iff_lt.mp hs, ?_⟩
  intro j
  induction j with
  | zero => simpa only [Nat.zero_add] using es
  | succ j ih =>
    have eq := Nat.le_antisymm (next_le j (j+d) ih.symm) (next_le (j+d) j ih)
    have e := shift (j+d) j ih (t (j+d+1) - t (j+d))
    rw [Nat.add_sub_of_le (inc.monotone (Nat.le_succ _)), eq,
        Nat.add_sub_of_le (inc.monotone (Nat.le_succ _))] at e
    simpa only [Nat.succ_add, Nat.succ_eq_add_one] using e

/-- If the relative frequencies are the squares and trials are independent, then a sequence of outcomes that repeats with
a period is excluded, for a run on at least four strips in which two different strips have positive shares. A word that begins with one of them and ends with
the other would have to occur, and it never does. -/
theorem no_period {W : World} (R : AsTheSquares W) (T : TriesTogether W)
    {n : ℕ} (four : 4 ≤ n) (x : Minimal.Stages.Own.Runs n) (hx : Minimal.Stages.Own.NotAll x)
    (a b : Fin n) (ne : a ≠ b) (ha : 0 < shares x a) (hb : 0 < shares x b)
    (d : ℕ) (hd : 0 < d) (per : ∀ j, W.found x hx (j+d) = W.found x hx j) : False := by
  let p : Fin (d+1) → Fin n := fun i => if i.val = 0 then a else b
  have hpow : 4 ≤ n^(d+1) := by
    rw [pow_succ]
    have npos : 0 < n := by omega
    have nd : 1 ≤ n^d := pow_pos npos d
    exact four.trans (by simpa using Nat.mul_le_mul_right n nd)
  have word := every_word R T hpow (Nat.succ_pos _) x hx p
  have never : ∀ j, ¬ Word (W.found x hx) p j := by
    intro j h
    have first : W.found x hx j = a := by simpa [p] using h ⟨0,Nat.succ_pos d⟩
    have last : W.found x hx (j+d) = b := by simpa [p,hd.ne'] using h ⟨d,Nat.lt_succ_self d⟩
    exact ne (first.symm.trans ((per j).symm.trans last))
  have zero : Tendsto (far (Word (W.found x hx) p)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun M => by simp [far, never]
  have pos : 0 < ∏ i, shares x (p i) := by
    refine Finset.prod_pos (fun i _ => ?_)
    dsimp [p]
    split <;> assumption
  exact pos.ne' (tendsto_nhds_unique word zero)

/-- **An example in which the successive trials are not independent.** `W` reports, for the run `twoAlike` of Paper 50, a
fixed reading of the state at all successive visits of one occupant. Then the relative frequencies of `W` are not the
squares, or its trials are not independent in the sense of `TriesTogether`. -/
theorem visits_are_not_independent {O : Occupant} (A : AsWritten O) {W : World}
    (hit : O.X → Prop) (t : ℕ → ℕ) (inc : StrictMono t)
    (all : ∀ s, hit (at_time O.step O.start s) ↔ ∃ j, t j = s)
    (readout : O.X → Fin 4)
    (same : ∀ j, W.found twoAlike two_alike_left j = readout (at_time O.step O.start (t j)))
    (R : AsTheSquares W) : ¬ TriesTogether W := by
  intro T
  obtain ⟨d,hd,h⟩ := periodic_visits A hit t inc all
  have sum : ∑ i, heft (twoAlike i) = 2 := by
    rw [Fin.sum_univ_four, hefts.1, hefts.2.1, hefts.2.2.1, hefts.2.2.2]
  refine no_period R T (le_refl 4) twoAlike two_alike_left 0 1 (by decide) ?_ ?_ d hd ?_
  · rw [shares_heft, sum, hefts.1]
    norm_num
  · rw [shares_heft, sum, hefts.2.1]
    norm_num
  · intro j
    rw [same, same, h]

end RepeatedTrials
#print axioms RepeatedTrials.periodic_visits
#print axioms RepeatedTrials.no_period
#print axioms RepeatedTrials.visits_are_not_independent

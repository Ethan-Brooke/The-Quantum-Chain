/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import TheOtherStrips

/-!
**How often a system is found depends on the run, and not on the configuration in which it ends.** In each of three runs of two strips the first is stepped twice and the two are exchanged twice. The exchanges come last, between the two steps, or first. The initial configurations agree, and so do the final ones (`same_end`). Under the condition of `TheOtherStrips.lean` the second strip is found with the frequencies 0, 1/3 and 2/3 (`three_runs`). No function of the final configuration therefore gives the frequencies (`no_look_at_the_end`).
-/

set_option autoImplicit false
open Filter Topology
namespace Minimal.Stages.Own.Two.Traces.SameEnd
open Minimal.Stages.Own.Two.Often
open Minimal.Stages.Own.Two.Traces.OneForThree
open Simple (turn val)
variable {W : Often.World}

/-- one operation on two strips: a step of the first, a step of the second, or their exchange -/
inductive Op | first | second | swap
deriving DecidableEq

/-- a configuration of two strips -/
abbrev Page := (Bool × Bool) × (Bool × Bool)

def act : Op → Page → Page
  | .first, s => (turn s.1, s.2)
  | .second, s => (s.1, turn s.2)
  | .swap, s => (s.2, s.1)

/-- the configuration at the end of a run -/
def ends : List Op → Page → Page
  | [], s => s
  | o :: w, s => ends w (act o s)

/-- the moments of each strip: its state after each operation that moves it -/
def seen : List Op → Page → List (Bool × Bool) × List (Bool × Bool)
  | [], _ => ([], [])
  | .first :: w, s => let r := seen w (act .first s); (turn s.1 :: r.1, r.2)
  | .second :: w, s => let r := seen w (act .second s); (r.1, turn s.2 :: r.2)
  | .swap :: w, s => let r := seen w (act .swap s); (s.2 :: r.1, s.1 :: r.2)

/-- the same, as the runs of the long-run series -/
def lists (w : List Op) (s : Page) : Runs 2 := ![(seen w s).1, (seen w s).2]

def blank : Page := ((false, false), (false, false))
def early : List Op := [.first, .first, .swap, .swap]
def middle : List Op := [.first, .swap, .swap, .first]
def late : List Op := [.swap, .swap, .first, .first]

/-- the final configurations agree, and each operation occurs equally often -/
theorem same_end : ends early blank = ends middle blank ∧ ends middle blank = ends late blank ∧
    ∀ o, early.count o = middle.count o ∧ middle.count o = late.count o := by
  refine ⟨by decide, by decide, fun o => ?_⟩
  cases o <;> decide

theorem amounts :
    (comesTo (lists early blank 0) = 2 ∧ comesTo (lists early blank 1) = 0) ∧
    (comesTo (lists middle blank 0) = 2 - 2 * Complex.I ∧ comesTo (lists middle blank 1) = -2 * Complex.I) ∧
    (comesTo (lists late blank 0) = -2 * Complex.I ∧ comesTo (lists late blank 1) = -2 - 2 * Complex.I) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp [lists, seen, early, middle, late, act, blank, turn, comesTo, val] <;> ring

theorem not_all : NotAll (lists early blank) ∧ NotAll (lists middle blank) ∧ NotAll (lists late blank) := by
  refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩, 0, ?_⟩
  · rw [amounts.1.1]; norm_num
  · rw [amounts.2.1.2]; simp
  · rw [amounts.2.2.1]; simp

theorem shares_are : shares (lists early blank) 1 = 0 ∧ shares (lists middle blank) 1 = 1 / 3 ∧ shares (lists late blank) 1 = 2 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [shares, Fin.sum_univ_two, amounts.1.1, amounts.1.2]; simp
  · rw [shares, Fin.sum_univ_two, amounts.2.1.1, amounts.2.1.2]; norm_num [Complex.normSq_apply]
  · rw [shares, Fin.sum_univ_two, amounts.2.2.1, amounts.2.2.2]; norm_num [Complex.normSq_apply]

/-- **Three runs with the same initial and the same final configuration.** Under the condition of `TheOtherStrips.lean` the second strip is found with the frequencies 0, 1/3 and 2/3. -/
theorem three_runs (one : OneThing W) :
    Tendsto (Often.part (W.found (lists early blank) not_all.1) 1) atTop (𝓝 0) ∧
    Tendsto (Often.part (W.found (lists middle blank) not_all.2.1) 1) atTop (𝓝 (1 / 3)) ∧
    Tendsto (Often.part (W.found (lists late blank) not_all.2.2) 1) atTop (𝓝 (2 / 3)) := by
  have b : ∀ (x : Runs 2) (hx : NotAll x) (c : Fin 2), Tendsto (Often.part (W.found x hx) c) atTop (𝓝 (shares x c)) :=
    fun x hx c => one_thing_iff_born.mp one x hx c
  refine ⟨?_, ?_, ?_⟩
  · have := b _ not_all.1 1; rwa [shares_are.1] at this
  · have := b _ not_all.2.1 1; rwa [shares_are.2.1] at this
  · have := b _ not_all.2.2 1; rwa [shares_are.2.2] at this

/-- some rule gives the frequency from the final configuration -/
def FixedByTheEnd (W : Often.World) : Prop :=
  ∃ rule : Page → ℝ, ∀ (w : List Op) (s : Page) (h : NotAll (lists w s)), Tendsto (Often.part (W.found (lists w s) h) 1) atTop (𝓝 (rule (ends w s)))

/-- **No function of the final configuration gives the frequency.** `look` is anything that can be learned from that configuration alone -/
theorem no_look_at_the_end (one : OneThing W) {L : Type*} (look : Page → L) (rule : L → ℝ) :
    ¬ ∀ (w : List Op) (s : Page) (h : NotAll (lists w s)), Tendsto (Often.part (W.found (lists w s) h) 1) atTop (𝓝 (rule (look (ends w s)))) := by
  intro all
  have a := tendsto_nhds_unique (all early blank not_all.1) (three_runs one).1
  have b := tendsto_nhds_unique (all middle blank not_all.2.1) (three_runs one).2.1
  rw [same_end.1, b] at a
  norm_num at a

/-- the case in which the configuration itself is known -/
theorem not_from_the_end (one : OneThing W) : ¬ FixedByTheEnd W := fun ⟨rule, all⟩ => no_look_at_the_end one id rule all

/-- If the final configuration determined the frequencies, the condition would not hold. -/
theorem one_or_the_other (W : Often.World) : ¬ (OneThing W ∧ FixedByTheEnd W) := fun h => not_from_the_end h.1 h.2

end Minimal.Stages.Own.Two.Traces.SameEnd

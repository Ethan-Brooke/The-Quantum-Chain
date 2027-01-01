/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import InTheLongRun
import SeriesPlainly

/-!
**Runs that leave no trace, with weaker conditions.** The conditions of `NoTraces.lean` are required here only for four strips or more (`Wide`). For fewer strips it is required only that empty strips can be added at the end (`Pad`). No strip is renamed. The two together are equivalent to the condition that the runs leave no trace (`exact_test`).
-/

set_option autoImplicit false
open Filter Topology
namespace Minimal.Stages.Own.Two.Traces.FourOrMore
open Minimal.Stages.Own.Two.Often
open Minimal.Stages.Own.Two.Order (among among_left)
open Minimal.Stages.Own.Plain (ComesBack)

/-- At four strips or more: the order of the moments, the pairing of the two bits and a further round make no difference, an empty strip is not found, and what is done without loss among the other strips makes no difference. No strip is renamed. -/
def Wide (W : Often.World) : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    SeriesPlain (W.found (n := n)) ∧
    ∀ (F : List (Doing n)) c, ComesBack Plain.Alike F → LeftAlone F c →
    ∀ (x : Runs n) (hx : NotAll x) (hy : NotAll (allOf F x)),
      AsOften (Often.part (W.found _ hy) c) (Often.part (W.found x hx) c)

/-- Below four strips: strips without moments are added at the end until there are four. The old strips are found as often as before. -/
def Pad (W : Often.World) : Prop :=
  ∀ (n : ℕ) (h : n < 4) (x : Runs n) (hx : NotAll x) (c : Fin n),
    let e : Fin n ↪ Fin 4 := Fin.castLEEmb h.le
    AsOften (Often.part (W.found (among e x) (among_left e hx)) (e c))
      (Often.part (W.found x hx) c)

/-- Every strip is found as often as its share of the squares, for every number of strips. That the frequencies converge is not assumed. -/
theorem all_weights {W : Often.World} (wide : Wide W) (pad : Pad W)
    {n : ℕ} (x : Runs n) (hx : NotAll x) (c : Fin n) :
    Tendsto (Often.part (W.found x hx) c) atTop (𝓝 (shares x c)) := by
  by_cases hn : 4 ≤ n
  · exact series_from_four (wide n hn).1 (wide n hn).2 hn x hx c
  have h : n < 4 := lt_of_not_ge hn
  let e : Fin n ↪ Fin 4 := Fin.castLEEmb h.le
  have big := series_from_four (wide 4 le_rfl).1 (wide 4 le_rfl).2
    le_rfl (among e x) (among_left e hx) (e c)
  have arith : shares (among e x) (e c) = shares x c :=
    the_squares_leave_none.same e x hx c
  rw [arith] at big
  have diff : Tendsto (fun N => Often.part (W.found _ (among_left e hx)) (e c) N -
      Often.part (W.found x hx) c N) atTop (𝓝 0) := pad n h x hx c
  have result := big.sub diff
  rw [sub_zero] at result
  exact result.congr fun N => sub_sub_cancel _ _

/-- The two conditions say that the runs leave no trace. Invariance under renaming of the strips is a consequence. -/
theorem exact_test (W : Often.World) :
    Wide W ∧ Pad W ↔ NoTraceInTries W := by
  constructor
  · rintro ⟨wide,pad⟩
    exact if_the_squares (fun x hx c => all_weights wide pad x hx c)
  · intro h
    exact ⟨fun n _ => back_from_the_weights (fun x hx c => in_the_long_run h x hx c),
      fun n lt x hx c => h.same (Fin.castLEEmb lt.le) x hx _ c⟩

end Minimal.Stages.Own.Two.Traces.FourOrMore

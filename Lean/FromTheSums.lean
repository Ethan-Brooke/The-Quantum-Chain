/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import FourOrMore

/-!
**Born's rule for the strip at which a system is found, from four conditions.**

A run is given by the list of moments of each strip. `W.found x hx j` is the strip at which the system is found after the run `x` in the repetition `j`. The conditions concern relative frequencies in the limit:

1. how often the system is found is fixed by the sums of the moments (`FixedByTheSums`),
2. it is not found at a strip without moments (`Vacant`),
3. what is done without loss among the other strips makes no difference at this one, for four strips or more (`AmongTheOthers`),
4. for fewer than four strips, empty strips can be added at the end (`FourOrMore.Pad`).

Then every strip is found as often as its share of the squares (`born_where_it_is_found`), and conversely (`born_iff_the_four`). `ThreeComparisons.lean` and `TheOtherStrips.lean` replace these conditions by weaker ones.

The conditions are hypotheses. It is not proved that they hold for real systems.
-/

set_option autoImplicit false
open Filter Topology
namespace Minimal.Stages.Own.Two.Traces
open Minimal.Stages.Own.Two.Often
open Minimal.Stages.Own.Plain (ComesBack alike_sum)
variable {n : ℕ}

/-- **1. How often is fixed by the sums.** Two runs whose moments have the same sum at every strip are found equally often at every strip. -/
def FixedByTheSums (W : Often.World) : Prop :=
  ∀ {n : ℕ} (x y : Runs n) (hx : NotAll x) (hy : NotAll y), (∀ i, comesTo (x i) = comesTo (y i)) →
    ∀ c, AsOften (Often.part (W.found x hx) c) (Often.part (W.found y hy) c)

/-- **2. It is not found where it has not been,** as a limit. -/
def Vacant (W : Often.World) : Prop :=
  ∀ {n : ℕ} (x : Runs n) (hx : NotAll x) (i : Fin n), x i = [] → Tendsto (Often.part (W.found x hx) i) atTop (𝓝 0)

/-- **3. What is done among the other strips,** at four strips or more. -/
def AmongTheOthers (W : Often.World) : Prop :=
  ∀ {n : ℕ}, 4 ≤ n → ∀ (F : List (Doing n)) (c : Fin n), ComesBack Plain.Alike F → LeftAlone F c →
    ∀ (x : Runs n) (hx : NotAll x) (hy : NotAll (allOf F x)), AsOften (Often.part (W.found _ hy) c) (Often.part (W.found x hx) c)

/-- **The order of the moments, the pairing of the sides and a further round are no conditions.** They do not change the sums, so the first condition gives them. -/
theorem order_and_rounds {W : Often.World} (p : FixedByTheSums W) (n : ℕ) :
    (∀ (x y : Runs n) (hx : NotAll x) (hy : NotAll y), (∀ i, Plain.Alike (x i) (y i)) → ∀ c, AsOften (Often.part (W.found x hx) c) (Often.part (W.found y hy) c)) ∧
    ∀ (x : Runs n) (i : Fin n) (hx : NotAll x) (hy : NotAll (Function.update x i (x i ++ cycle))), x i ≠ [] →
      ∀ c, AsOften (Often.part (W.found _ hy) c) (Often.part (W.found x hx) c) := by
  refine ⟨fun x y hx hy al c => p x y hx hy (fun i => alike_sum (al i)) c, fun x i hx hy _ c => ?_⟩
  refine p _ x hy hx (fun j => ?_) c
  by_cases ji : j = i
  · subst ji; rw [Function.update_self, comesTo_two, comesTo_cycle, add_zero]
  · rw [Function.update_of_ne ji]

theorem wide_of {W : Often.World} (p : FixedByTheSums W) (v : Vacant W) (e : AmongTheOthers W) : FourOrMore.Wide W := fun n hn =>
  ⟨⟨(order_and_rounds p n).1, (order_and_rounds p n).2, fun x hx i hi => v x hx i hi⟩, fun F c lost hc x hx hy => e hn F c lost hc x hx hy⟩

/-- **Born's rule for where it is found,** for every number of strips. -/
theorem born_where_it_is_found {W : Often.World} (p : FixedByTheSums W) (v : Vacant W) (e : AmongTheOthers W) (pad : FourOrMore.Pad W)
    (x : Runs n) (hx : NotAll x) (c : Fin n) : Tendsto (Often.part (W.found x hx) c) atTop (𝓝 (shares x c)) :=
  FourOrMore.all_weights (wide_of p v e) pad x hx c

/-- **The converse:** where every strip is found as often as its share of the squares, the four conditions hold. -/
theorem the_four_from_the_weights {W : Often.World}
    (all : ∀ {n : ℕ} (x : Runs n) (hx : NotAll x) (c : Fin n), Tendsto (Often.part (W.found x hx) c) atTop (𝓝 (shares x c))) :
    FixedByTheSums W ∧ Vacant W ∧ AmongTheOthers W ∧ FourOrMore.Pad W := by
  obtain ⟨wide, pad⟩ := (FourOrMore.exact_test W).2 (if_the_squares all)
  refine ⟨fun {n} x y hx hy h c => ?_, fun {n} x hx i hi => ?_, fun {n} hn F c lost hc x hx hy => (wide n hn).2 F c lost hc x hx hy, pad⟩
  · have e := h
    have s : shares x c = shares y c := by unfold shares; simp only [e]
    exact both_to (all x hx c) (by rw [s]; exact all y hy c)
  · have z : shares x i = 0 := by unfold shares; rw [hi]; simp [comesTo]
    have t := all x hx i
    rwa [z] at t

/-- **The four conditions are equivalent to Born's rule for the strip at which a system is found.** -/
theorem born_iff_the_four (W : Often.World) :
    (FixedByTheSums W ∧ Vacant W ∧ AmongTheOthers W ∧ FourOrMore.Pad W) ↔
      ∀ {n : ℕ} (x : Runs n) (hx : NotAll x) (c : Fin n), Tendsto (Often.part (W.found x hx) c) atTop (𝓝 (shares x c)) :=
  ⟨fun ⟨p, v, e, pad⟩ _ x hx c => born_where_it_is_found p v e pad x hx c, the_four_from_the_weights⟩

end Minimal.Stages.Own.Two.Traces

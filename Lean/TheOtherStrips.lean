/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import SameShare

/-!
**What happens among the other strips makes no difference to how often a system is found at this one** (`OneThing`). This is the condition from which the article derives Born's rule for the strip at which a system is found. Three things can happen among the other strips (`Elsewhere`):

1. something is done there without loss, for four strips or more,
2. the system passes through one more cycle at one of them, for four strips or more,
3. there is one more strip, at which the system has not been.

The condition is equivalent to the three of `OneMoreRound.lean` (`one_thing_iff_three`), and to Born's rule for the strip at which a system is found (`one_thing_iff_born`). None of the three cases can be omitted (`each_case_is_needed`). The condition does not mention the square. The amplitude enters only in that runs with a vanishing amplitude are excluded. In case 1 loss is judged by the values of the bits, up to complete cycles, which is a weaker requirement on the world than the printed one (Appendix B of the Technical Supplement).

The condition is a hypothesis. It is not proved that it holds for real systems.
-/

set_option autoImplicit false
open Filter Topology
namespace Minimal.Stages.Own.Two.Traces.OneForThree
open Minimal.Stages.Own.Two.Often
open Minimal.Stages.Own.Two.Order (among among_left)
open Minimal.Stages.Own.Plain (ComesBack)
variable {W : Often.World}

/-- **What can happen among the other strips.** `Elsewhere x c y d`: the run `y` results from the run `x` by something that happens among the strips other than `c`, and `d` is the strip `c` afterwards. -/
inductive Elsewhere : ∀ {n m : ℕ}, Runs n → Fin n → Runs m → Fin m → Prop
  /-- (i) something is done there without loss, by processes none of which exchanges `c` with another strip -/
  | done {n : ℕ} (four : 4 ≤ n) (F : List (Doing n)) (c : Fin n) (lost : ComesBack Plain.Alike F) (hc : LeftAlone F c) (x : Runs n) :
      Elsewhere x c (allOf F x) c
  /-- (ii) the system passes through one more cycle at a strip other than `c` that has a moment -/
  | round {n : ℕ} (four : 4 ≤ n) (x : Runs n) (c i : Fin n) (other : i ≠ c) (there : x i ≠ []) :
      Elsewhere x c (Function.update x i (x i ++ cycle)) c
  /-- (iii) there is one more strip, without moments -/
  | room {n : ℕ} (i : Fin (n + 1)) (x : Runs n) (c : Fin n) :
      Elsewhere x c (among i.succAboveEmb x) (i.succAboveEmb c)

/-- **The condition.** What happens among the other strips makes no difference to how often the system is found at this one. -/
def OneThing (W : Often.World) : Prop :=
  ∀ {n m : ℕ} {x : Runs n} {c : Fin n} {y : Runs m} {d : Fin m}, Elsewhere x c y d →
    ∀ (hx : NotAll x) (hy : NotAll y), AsOften (Often.part (W.found y hy) d) (Often.part (W.found x hx) c)

/-- if nothing changes at the others, nothing changes here, since the shares sum to one -/
theorem here_too {n : ℕ} {f g : ℕ → Fin n} (i : Fin n) (h : ∀ c, c ≠ i → AsOften (Often.part f c) (Often.part g c)) :
    AsOften (Often.part f i) (Often.part g i) := by
  classical
  have t := tendsto_finsetSum (Finset.univ.erase i) fun c hc => h c (Finset.ne_of_mem_erase hc)
  rw [Finset.sum_const_zero] at t
  have := t.neg; rw [neg_zero] at this
  refine this.congr fun M => ?_
  have a := Needed.all_in_all f M
  have b := Needed.all_in_all g M
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at a b
  rw [Finset.sum_sub_distrib]; linarith

/-- **The condition is equivalent to the three of `OneMoreRound.lean`.** -/
theorem one_thing_iff_three : OneThing W ↔ (OneMoreRound.Round W ∧ AmongTheOthers W ∧ Needed.Room W) := by
  constructor
  · intro one
    refine ⟨fun four x i hx hy there c => ?_, fun four F c lost hc x hx hy => one (.done four F c lost hc x) hx hy,
      fun i x hx c => one (.room i x c) hx (among_left _ hx)⟩
    have others : ∀ c, c ≠ i → AsOften (Often.part (W.found _ hy) c) (Often.part (W.found x hx) c) :=
      fun c hc => one (.round four x c i (Ne.symm hc) there) hx hy
    by_cases h : c = i
    · subst h; exact here_too c others
    · exact others c h
  · rintro ⟨D, A, R⟩ n m x c y d e hx hy
    cases e with
    | done four F c lost hc x => exact A four F c lost hc x hx hy
    | round four x c i other there => exact D four x i hx hy there c
    | room i x c => exact R i x hx c

/-- **Born's rule for the strip at which a system is found holds if and only if what happens among the other strips makes no difference.** -/
theorem one_thing_iff_born : OneThing W ↔
    ∀ {n : ℕ} (x : Runs n) (hx : NotAll x) (c : Fin n),
      Tendsto (Often.part (W.found x hx) c) atTop (𝓝 (shares x c)) :=
  one_thing_iff_three.trans (OneMoreRound.three W)

/-- **None of the three cases can be omitted.** For each there is a rule that satisfies the other two and violates this one. -/
theorem each_case_is_needed :
    (∃ U : Often.World, ¬ OneThing U ∧ AmongTheOthers U ∧ Needed.Room U) ∧
    (∃ U : Often.World, ¬ OneThing U ∧ OneMoreRound.Round U ∧ Needed.Room U) ∧
    (∃ U : Often.World, ¬ OneThing U ∧ OneMoreRound.Round U ∧ AmongTheOthers U) := by
  obtain ⟨⟨u, d, a, r⟩, ⟨v, e, b, s⟩, ⟨w, f, c, t⟩⟩ := OneMoreRound.independent
  exact ⟨⟨u, fun h => d (one_thing_iff_three.1 h).1, a, r⟩, ⟨v, fun h => b (one_thing_iff_three.1 h).2.1, e, s⟩,
    ⟨w, fun h => t (one_thing_iff_three.1 h).2.2, f, c⟩⟩

end Minimal.Stages.Own.Two.Traces.OneForThree

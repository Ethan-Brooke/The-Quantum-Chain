/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import OneMoreRound

/-!
**Strips with the same share of the squares are found equally often** (`SameShare`), in whatever runs and for whatever numbers of strips. This single condition is equivalent to the three of `OneMoreRound.lean` (`same_share_iff_three`) and to Born's rule for the strip at which a system is found (`same_share_iff_born`). In contrast to the three it mentions the square.
-/

open Filter Topology
namespace Minimal.Stages.Own.Two.Traces.OneForThree
open Minimal.Stages.Own.Two.Often
open Minimal.Stages.Own.Two.Order (among among_left among_at)
open Complex

variable {W : Often.World}

/-- **Two strips with the same share of the squares are found equally often.** -/
def SameShare (W : Often.World) : Prop :=
  ∀ {n m : ℕ} (x : Runs n) (y : Runs m) (hx : NotAll x) (hy : NotAll y) (c : Fin n) (d : Fin m),
    shares x c = shares y d → AsOften (Often.part (W.found x hx) c) (Often.part (W.found y hy) d)

/-- one more cycle changes no share of the squares -/
theorem shares_round {n : ℕ} (x : Runs n) (i : Fin n) (c : Fin n) :
    shares (Function.update x i (x i ++ cycle)) c = shares x c := by
  have e : ∀ j, comesTo (Function.update x i (x i ++ cycle) j) = comesTo (x j) := by
    intro j
    by_cases h : j = i
    · subst h; rw [Function.update_self, comesTo_two, comesTo_cycle, add_zero]
    · rw [Function.update_of_ne h]
  simp only [shares, e]

theorem round_of (S : SameShare W) : OneMoreRound.Round W :=
  fun _ x i hx hy _ c => S _ _ hy hx c c (shares_round x i c)

theorem among_of (S : SameShare W) : AmongTheOthers W :=
  fun four _ c lost hc _ hx hy => S _ _ hy hx c c (Needed.squares_stay lost hc four hx hy)

theorem room_of (S : SameShare W) : Needed.Room W :=
  fun i x hx c => S _ _ (among_left _ hx) hx (i.succAboveEmb c) c (Needed.shares_among _ x c)

/-- the three conditions imply it -/
theorem of_three (D : OneMoreRound.Round W) (A : AmongTheOthers W) (R : Needed.Room W) : SameShare W := by
  intro n m x y hx hy c d h
  have a := OneMoreRound.weights D A R x hx c
  have b := OneMoreRound.weights D A R y hy d
  rw [h] at a
  have t := a.sub b
  rw [sub_self] at t
  exact t

/-- **It is equivalent to the three conditions.** -/
theorem same_share_iff_three : SameShare W ↔ (OneMoreRound.Round W ∧ AmongTheOthers W ∧ Needed.Room W) :=
  ⟨fun S => ⟨round_of S, among_of S, room_of S⟩, fun ⟨D, A, R⟩ => of_three D A R⟩

/-- **It is equivalent to Born's rule for the strip at which a system is found.** -/
theorem same_share_iff_born : SameShare W ↔
    ∀ {n : ℕ} (x : Runs n) (hx : NotAll x) (c : Fin n),
      Tendsto (Often.part (W.found x hx) c) atTop (𝓝 (shares x c)) :=
  same_share_iff_three.trans (OneMoreRound.three W)

end Minimal.Stages.Own.Two.Traces.OneForThree

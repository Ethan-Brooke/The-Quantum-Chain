/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import TheOtherStrips

/-!
**How strong the condition of `TheOtherStrips.lean` is.** It can be satisfied (`it_can_hold`). It does not follow from the rules of the model (`it_is_not_had`). There is a rule for every visibility between zero and one, and only the one with the visibility one satisfies it (`only_one_visibility`). No weaker condition implies Born's rule for the strip at which a system is found (`no_weaker_input`).
-/

open Filter Topology
namespace Minimal.Stages.Own.Two.Traces.OneForThree
open Minimal.Stages.Own.Two.Often
open Needed

/-- each strip is found as often as its share of the squares -/
def Born (W : Often.World) : Prop :=
  ∀ {n : ℕ} (x : Runs n) (hx : NotAll x) (c : Fin n), Tendsto (Often.part (W.found x hx) c) atTop (𝓝 (shares x c))

/-- **Among the shares (S9.4) for the different visibilities, only those with the visibility one satisfy the condition.** All satisfy its first and its third case. -/
theorem only_one_visibility (a b : ℕ) (h : a ≤ b) (b0 : 0 < b) :
    AmongTheOthers (mixed a b h b0).world ∧ Needed.Room (mixed a b h b0).world ∧ (OneThing (mixed a b h b0).world ↔ a = b) := by
  have A : AmongTheOthers (mixed a b h b0).world := (three_for_every_visibility a b h b0).2.1
  have R : Needed.Room (mixed a b h b0).world := mixed_room a b h b0
  refine ⟨A, R, ?_⟩
  rw [one_thing_iff_three, ← first_iff_one a b h b0, OneMoreRound.profile_iff A R]
  exact ⟨fun t => t.1, fun d => ⟨d, A, R⟩⟩

/-- **The condition can be satisfied.** -/
theorem it_can_hold : ∃ W : Often.World, OneThing W :=
  ⟨_, (only_one_visibility 1 1 le_rfl one_pos).2.2.2 rfl⟩

/-- **It does not follow from the rules of the model,** nor from its first and third case. -/
theorem it_is_not_had : ∃ W : Often.World, AmongTheOthers W ∧ Needed.Room W ∧ ¬ OneThing W :=
  ⟨_, (only_one_visibility 0 1 (Nat.zero_le _) one_pos).1, (only_one_visibility 0 1 (Nat.zero_le _) one_pos).2.1,
    fun o => absurd ((only_one_visibility 0 1 (Nat.zero_le _) one_pos).2.2.1 o) (by norm_num)⟩

/-- **No weaker condition is sufficient.** Whatever implies Born's rule for the strip at which a system is found implies the condition as well. -/
theorem no_weaker_input (C : Often.World → Prop) : (∀ W, C W → Born W) ↔ ∀ W, C W → OneThing W :=
  ⟨fun h W c => one_thing_iff_born.2 (h W c), fun h W c => one_thing_iff_born.1 (h W c)⟩

end Minimal.Stages.Own.Two.Traces.OneForThree

/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import FromTheSums

/-!
**Two strips with two moments each, found two to one.** The first strip has two equal moments, the second two that are a quarter of a cycle apart. The squared amplitudes are 8 and 4. Under the four conditions of `FromTheSums.lean` the frequencies are 2/3 and 1/3 (`two_to_one`), and not 1/2 and 1/2, as they would be if moments were counted.
-/

open Filter Topology
namespace Minimal.Stages.Own.Two.Traces
open Minimal.Stages.Own.Two.Often
open Complex

/-- Two strips with the amplitudes `2 + 2i` and `2`, each with two moments. -/
def twoStrips : Runs 2 := ![[(true, true), (true, true)], [(true, true), (true, false)]]

theorem comes_first : comesTo (twoStrips 0) = 2 + 2 * I := by
  simp [twoStrips, comesTo, Simple.val]
  ring

theorem comes_second : comesTo (twoStrips 1) = 2 := by
  simp [twoStrips, comesTo, Simple.val]
  ring

theorem twoStrips_left : NotAll twoStrips := ⟨1, by rw [comes_second]; norm_num⟩

theorem share_first : shares twoStrips 0 = 2 / 3 := by
  have a : normSq (2 + 2 * I) = 8 := by simp [normSq_apply]; norm_num
  have b : normSq (2 : ℂ) = 4 := by simp; norm_num
  rw [shares, Fin.sum_univ_two, comes_first, comes_second, a, b]
  norm_num

theorem share_second : shares twoStrips 1 = 1 / 3 := by
  have a : normSq (2 + 2 * I) = 8 := by simp [normSq_apply]; norm_num
  have b : normSq (2 : ℂ) = 4 := by simp; norm_num
  rw [shares, Fin.sum_univ_two, comes_first, comes_second, a, b]
  norm_num

/-- **Two to one.** Under the four conditions the system is found at the first strip in 2/3 of the repetitions and at the second in 1/3. -/
theorem two_to_one {W : Often.World} (p : FixedByTheSums W) (v : Vacant W) (e : AmongTheOthers W)
    (pad : FourOrMore.Pad W) :
    Tendsto (Often.part (W.found twoStrips twoStrips_left) 0) atTop (𝓝 (2 / 3)) ∧
      Tendsto (Often.part (W.found twoStrips twoStrips_left) 1) atTop (𝓝 (1 / 3)) := by
  refine ⟨?_, ?_⟩
  · rw [← share_first]; exact born_where_it_is_found p v e pad twoStrips twoStrips_left 0
  · rw [← share_second]; exact born_where_it_is_found p v e pad twoStrips twoStrips_left 1

/-- A rule that divides equally between the two strips therefore violates one of the four conditions. -/
theorem not_equal_split {W : Often.World} (p : FixedByTheSums W) (v : Vacant W) (e : AmongTheOthers W)
    (pad : FourOrMore.Pad W) :
    ¬ Tendsto (Often.part (W.found twoStrips twoStrips_left) 0) atTop (𝓝 (1 / 2)) := fun h => by
  have := tendsto_nhds_unique h (two_to_one p v e pad).1
  norm_num at this

end Minimal.Stages.Own.Two.Traces

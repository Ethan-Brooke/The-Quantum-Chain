/- 
APF Foundation Ledger — supplied original world, Seeker 109.
name: APFSeeker_two_coupled_knocks_preserve_all_mark_readings_exactly_for_two_fixed_rings
title: The two native coupled knocks preserve every mark reading exactly when both original ring readings belong to the four fixed states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original occupancy and whole resource valuation. D231, D272 and the original two-modulator projection theorems. Seeker 106 and Sib 320.
status: A theorem on the specified original native fragment for arbitrary raw memory and grid state.
statement: pairedReadings109 and pairedFixed109 identify all the listed and internal Boolean readings after the two executed coupled steps, and twoKnocks109 gives the actual execution and its kept resource.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld
import Theorems.Thm_APFMark_two_modulators_in_one_context_each_places_part_runs_as_the_one_modulator_context_the_two_knocks_commute_and_the_carriers_records_see_only_the_difference_of_the_two_counts
import Theorems.Thm_APFSeeker_two_knocks_return_a_ring_reading_exactly_at_four_states

set_option autoImplicit false

namespace Seeker.Ring109

open LawsOfForm APFMark.Inside APFMark.Wired APFPaper1.Continuation

/-- A single ring reading holds the values of its feedback cell and all eight ring cells. -/
private theorem oneReading (z w : APFMark.Inside.St modulator) :
    readsCell z = readsCell w ↔ ∀ j, value (z.2 j) = value (w.2 j) := by
  constructor
  · intro h j
    refine Fin.cases (congrArg Prod.fst h) (fun k => ?_) j
    exact congrFun (congrArg Prod.snd h) k
  · intro h
    exact Prod.ext (h 0) (funext fun k => h k.succ)

/-- Every internal mark occurs in one of the two original ring readings. -/
private theorem bothReadings (z w : APFMark.Inside.St twoModulators) :
    (∀ j, value (z.2 j) = value (w.2 j)) ↔
      readsCell (firstOf z) = readsCell (firstOf w) ∧
      readsCell (secondOf z) = readsCell (secondOf w) := by
  rw [oneReading, oneReading]
  constructor
  · intro h
    exact ⟨fun j => h ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by decide)⟩,
      fun j => h ⟨j.val + 9, Nat.add_lt_add_right j.isLt 9⟩⟩
  · rintro ⟨left, right⟩ j
    by_cases small : j.val < 9
    · exact left ⟨j.val, small⟩
    · have bound : j.val - 9 < 9 := by have := j.isLt; change j.val < 18 at this; omega
      let k : Fin 18 := ⟨j.val - 9 + 9, Nat.add_lt_add_right bound 9⟩
      have idx : k = j := Fin.ext (show j.val - 9 + 9 = j.val by omega)
      have h : value (z.2 k) = value (w.2 k) := right ⟨j.val - 9, bound⟩
      exact (congrArg (fun i : Fin 18 => value (z.2 i)) idx.symm).trans
        (h.trans (congrArg (fun i : Fin 18 => value (w.2 i)) idx))

/-- The two projections of the coupled fragment are the native one-ring knocks. -/
private theorem coupledParts (z : APFMark.Inside.St twoModulators) :
    firstOf (knockFirst (knockSecond z)) = knockIn cellIn (firstOf z) ∧
    secondOf (knockFirst (knockSecond z)) = knockIn cellIn (secondOf z) := by
  have l := a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part (knockSecond z)
  have r := a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part z
  exact ⟨l.1.trans (congrArg (knockIn cellIn) r.2), l.2.trans r.1⟩

/-- Each of the physical fragment's two iterations acts on both original rings. -/
theorem pairedReadings109 (a : APFOne.GCtx) (x : APFOne.St (a, twoModulators)) :
    let z := (APFOne.act (.knockBoth a) (APFOne.act (.knockBoth a) x)).2
    ((∀ i, value (z.1 i) = value (x.2.1 i)) ∧ ∀ j, value (z.2 j) = value (x.2.2 j)) ↔
      readsCell (knockIn cellIn (knockIn cellIn (firstOf x.2))) = readsCell (firstOf x.2) ∧
      readsCell (knockIn cellIn (knockIn cellIn (secondOf x.2))) = readsCell (secondOf x.2) := by
  let z := (APFOne.act (.knockBoth a) (APFOne.act (.knockBoth a) x)).2
  have listed : ∀ i, value (z.1 i) = value (x.2.1 i) := by
    intro i
    fin_cases i <;> rfl
  have l := coupledParts (knockFirst (knockSecond x.2))
  have r := coupledParts x.2
  have left : firstOf z = knockIn cellIn (knockIn cellIn (firstOf x.2)) :=
    l.1.trans (congrArg (knockIn cellIn) r.1)
  have right : secondOf z = knockIn cellIn (knockIn cellIn (secondOf x.2)) :=
    l.2.trans (congrArg (knockIn cellIn) r.2)
  have h := bothReadings z x.2
  rw [left, right] at h
  exact ⟨fun v => h.mp v.2, fun v => ⟨listed, h.mpr v⟩⟩

/-- The literal word of two native coupled fragments executes and keeps the same
resource as one such fragment. The record book is preserved. -/
theorem twoKnocks109 (a : APFOne.GCtx) (x : APFOne.St (a, twoModulators)) :
    let k := APFOne.Fr.knockBoth a
    let w := Word.cons k (Word.single k)
    let y := APFOne.act k (APFOne.act k x)
    Executes APFOne.step w x y ∧ y.1.1 = x.1.1 ∧
      APFOne.resource (a, twoModulators) ⟨(a, twoModulators), w⟩ =
        APFOne.resource (a, twoModulators) ⟨(a, twoModulators), Word.single k⟩ := by
  refine ⟨⟨_, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩, rfl⟩, rfl, ?_⟩
  change _ ∪ (_ ∪ ∅) = _ ∪ ∅
  simp

/-- All mark readings agree after two physical knocks precisely on the sixteen
ordered pairs of the four one-ring readings. -/
theorem pairedFixed109 (a : APFOne.GCtx) (x : APFOne.St (a, twoModulators)) :
    let y := APFOne.act (.knockBoth a) (APFOne.act (.knockBoth a) x)
    let fixedStates : List APFPaper5.K1.SideAndRing.St :=
      [(false, fun _ => false), (false, fun _ => true), (true, fun _ => false),
        (true, fun j : Fin 8 => decide (j.val % 4 ≠ 0))]
    ((∀ i, value (y.2.1 i) = value (x.2.1 i)) ∧ ∀ j, value (y.2.2 j) = value (x.2.2 j)) ↔
      readsCell (firstOf x.2) ∈ fixedStates ∧ readsCell (secondOf x.2) ∈ fixedStates := by
  exact (pairedReadings109 a x).trans
    (and_congr (nativeFixed (firstOf x.2)) (nativeFixed (secondOf x.2)))

end Seeker.Ring109

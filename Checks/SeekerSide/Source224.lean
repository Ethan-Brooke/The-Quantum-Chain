import Definitions.Def_APFOne_WhatCanBeFoundInTurnFromAJoint
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper1.RecordOccupant APFB06.ByTheTie
namespace APFOne.ByTheTie

/-- 1. The joint the occupant's state holds at the tie is the antisymmetric joint. -/
theorem the_joint_at_the_tie_is_the_antisymmetric_joint (p0 : V3) :
    jointAtTheTie p0 = APFPaper6.TwoWays.singlet := by
  show APFPaper6.TwoWaysGrid.onlyAtJ p0 p0 APFPaper6.TwoWays.singlet p0 p0 = _
  simp [APFPaper6.TwoWaysGrid.onlyAtJ]

/-- 2. At the tie the side alike cannot be gained, the side opposed can, and each way can gain either
of its own sides. -/
theorem at_the_tie_only_the_side_opposed_can_be_gained_and_each_way_can_gain_either_side :
    ¬ APFPaper6.TwoWaysGrid.pairOpen true APFPaper6.TwoWays.singlet ∧
      APFPaper6.TwoWaysGrid.pairOpen false APFPaper6.TwoWays.singlet ∧
      (∀ s, APFPaper6.TwoWays.firstOpen s APFPaper6.TwoWays.singlet) ∧
      ∀ s, APFPaper6.TwoWays.secondOpen s APFPaper6.TwoWays.singlet := by
  refine ⟨?_, ?_, fun s => ?_, fun s => ?_⟩
  · simp [APFPaper6.TwoWaysGrid.pairOpen, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWays.singlet,
      APFPaper6.TwoWaysGrid.zeroJ]
  · simp [APFPaper6.TwoWaysGrid.pairOpen, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWays.singlet,
      APFPaper6.TwoWaysGrid.zeroJ]
  · cases s <;> simp [APFPaper6.TwoWays.firstOpen, APFPaper6.TwoWays.singlet]
  · cases s <;> simp [APFPaper6.TwoWays.secondOpen, APFPaper6.MarkWorld.SideOpen,
      APFPaper6.TwoWays.singlet]

/-- 3. After the first way gains a side, the second can gain only the other one. -/
theorem after_the_first_way_gains_a_side_the_second_can_gain_only_the_other (s : Bool) :
    APFPaper6.TwoWays.secondOpen (!s) (APFPaper6.TwoWays.gainFirst s APFPaper6.TwoWays.singlet) ∧
      ¬ APFPaper6.TwoWays.secondOpen s (APFPaper6.TwoWays.gainFirst s APFPaper6.TwoWays.singlet) := by
  cases s <;> simp [APFPaper6.TwoWays.secondOpen, APFPaper6.MarkWorld.SideOpen,
    APFPaper6.TwoWays.gainFirst, APFPaper6.TwoWays.singlet]

theorem found_in_turn_at_the_tie_iff (p0 : V3) (x : Two) :
    x ∈ allowed (foundInTurn (jointAtTheTie p0)) theTie ↔ x 1 = !x 0 := by
  have hall : x ∈ allowed (foundInTurn (jointAtTheTie p0)) theTie ↔
      foundInTurn (jointAtTheTie p0) () x := by
    constructor
    · intro h
      exact h () (Finset.mem_singleton_self _)
    · intro h r _
      exact h
  rw [hall]
  show (APFPaper6.TwoWays.firstOpen (x 0) (jointAtTheTie p0) ∧
    APFPaper6.TwoWays.secondOpen (x 1) (APFPaper6.TwoWays.gainFirst (x 0) (jointAtTheTie p0))) ↔ _
  rw [the_joint_at_the_tie_is_the_antisymmetric_joint]
  obtain ⟨-, -, hfirst, -⟩ := at_the_tie_only_the_side_opposed_can_be_gained_and_each_way_can_gain_either_side
  have h3 := after_the_first_way_gains_a_side_the_second_can_gain_only_the_other (x 0)
  constructor
  · rintro ⟨-, h2⟩
    cases hx : x 1 <;> cases hx0 : x 0 <;> rw [hx, hx0] at h2 <;> rw [hx0] at h3 <;> simp_all
  · intro h
    refine ⟨hfirst _, ?_⟩
    rw [h]
    exact h3.1

/-- 4. What can be found in turn from the tie is wholly joint by the tie: whether the two ways differ
is held, at "they differ", and each way is raw. -/
theorem what_can_be_found_in_turn_from_the_tie_is_wholly_joint_by_the_tie (p0 : V3) :
    WhollyJointByTheTie sideOfWay (foundInTurn (jointAtTheTie p0)) theTie Finset.univ
      (differ sideOfWay 0 1) := by
  have mem := found_in_turn_at_the_tie_iff p0
  have hheld : ReadingHeld (foundInTurn (jointAtTheTie p0)) theTie (differ sideOfWay 0 1) true := by
    refine ⟨⟨fun i => decide (i = 0), (mem _).2 rfl⟩, fun x hx => ?_⟩
    have h := (mem x).1 hx
    show xor (x 0) (x 1) = true
    rw [h]
    cases x 0 <;> rfl
  refine ⟨⟨fun x y h => ?_, ⟨fun _ => true, fun i => decide (i = 0), by decide⟩, ⟨true, hheld⟩,
    fun d _ => ?_⟩, fun F hF f => ?_⟩
  · show xor (sideOfWay 0 x) (sideOfWay 1 x) = xor (sideOfWay 0 y) (sideOfWay 1 y)
    rw [h 0 (Finset.mem_univ _), h 1 (Finset.mem_univ _)]
  · refine ⟨⟨fun i => decide (i = d), (mem _).2 ?_, ?_⟩, ⟨fun i => decide (i ≠ d), (mem _).2 ?_, ?_⟩⟩ <;>
      fin_cases d <;> decide
  · obtain ⟨m, -, hm⟩ := Finset.exists_of_ssubset hF
    fin_cases m
    · refine ⟨fun i => if i = 1 then f 1 else !f 1, (mem _).2 (by simp), fun e he => ?_⟩
      fin_cases e
      · exact absurd he hm
      · rfl
    · refine ⟨fun i => if i = 0 then f 0 else !f 0, (mem _).2 (by simp), fun e he => ?_⟩
      fin_cases e
      · rfl
      · exact absurd he hm

end APFOne.ByTheTie

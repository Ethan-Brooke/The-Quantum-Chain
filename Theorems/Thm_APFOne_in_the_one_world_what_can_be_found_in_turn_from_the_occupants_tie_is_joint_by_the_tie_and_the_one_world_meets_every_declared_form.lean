/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_in_the_one_world_what_can_be_found_in_turn_from_the_occupants_tie_is_joint_by_the_tie_and_the_one_world_meets_every_declared_form
title: In the one world the occupant keeps the tied pair's record and no record of either way; at the tie only the side opposed of the mark of the pair can be gained while each way can be found on either side; what can be found in turn from the tie is joint by the tie; the two ways of giving a way a side bill one record each; and the one world meets every declared form
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-26 21:41 and 21:46 Pacific (see Def_APFB06_JointByTheTie). A
 direction. No ruling. Def_APFPaper6_TheMarkOfThePair (the mark of the pair, its two sides "the two ways
 are on the same side" and "on opposite sides"; tiedAt, the antisymmetric joint). This seat's pass 214:
 the tie of 2026-11-20 is the joint record. Sib's ledger finding of 2026-11-26 (assembly ledger version 9):
 in the source's typing the tie is a third record, not a joint one. The pull-back seat's note on gauge of
 2026-11-14: "Colour is the standing example of 'relation recorded, members raw'".
status: Every statement is about the SUPPLIED one world of
 Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld, at the occupant of
 Def_APFOne_TheSourceDataOfTheOneWorld, and the SUPPLIED reading of Def_APFOne_WhatCanBeFoundInTurnFromAJoint.
 Nothing is derived from the inputs. The declared forms met are the six live ones and B03 and B05, which
 are retired as inputs in revision 2026-11-20.2 and kept as derived statements; B06's fidelity is NOT
 CERTIFIED. On the ledger the tie is a record of its own: no record of the two ways' own sides fixes it,
 so on the ledger's vocabulary the tied pair is not joint by the tie; it is in the joint's vocabulary,
 where a side is what can be gained.
statement: in words.
 1. The joint the occupant's state holds at the tie is the antisymmetric joint.
 2. There the side on which the two ways are alike cannot be gained, the side on which they are opposed
    can, and each way can gain either of its own sides.
 3. After the first way gains a side, the second can gain only the other one.
 4. What can be found in turn from the tie is wholly joint by the tie: whether the two ways differ is
    held, at "they differ", and each way is raw.
 5. The occupant's protocol keeps the tied pair's record and no record of either way.
 6. Reading the first way's record at the tie on either side keeps exactly one record; the two records
    differ; so the two ways of giving it a side bill the same.
 7. The one world meets every declared form, and at its occupant 4 and 5 hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17).
-/
import Definitions.Def_APFOne_WhatCanBeFoundInTurnFromAJoint
import Theorems.Thm_APFB06_joint_by_the_tie_a_raw_member_leaves_a_tie_a_relation_held_with_every_part_open_needs_a_record_of_the_whole_and_held_differences_close
import Theorems.Thm_APFOne_the_one_world_meets_all_eight_declared_forms_in_every_context_B05s_floor_holding_because_every_bill_is_a_whole_number_the_nested_context_among_them
import Theorems.Thm_APFOne_the_one_world_meets_the_proposed_form_of_the_reduced_B06_with_the_bill_said_of_processes_its_occupant_carrying_a_tied_pairs_record_and_the_modulators_side
import Theorems.Thm_APFOne_the_one_world_meets_seven_of_the_eight_declared_forms_in_every_context_and_B05_wherever_the_rows_keep_their_own_places_the_modulators_among_them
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

/-- 5. The occupant's protocol keeps the tied pair's record and no record of either way. -/
theorem the_occupant_keeps_the_tied_pairs_record_and_no_record_of_either_way (p0 : V3) :
    (Sum.inl (APFPaper6.TiedGrid.pairRec (0, 0) p0 false) : Rec gOne) ∈ maint gOne (pKeepOne p0) ∧
      ∀ (w : Bool) (c : GCtx) (p : V3) (s : Bool),
        (Sum.inl (APFPaper6.TiedGrid.wayRec w c p s) : Rec gOne) ∉ maint gOne (pKeepOne p0) := by
  refine ⟨(what_a_protocol_of_parts_keeps p0 true true _).2 (Or.inl ⟨rfl, rfl⟩), fun w c p s h => ?_⟩
  rcases (what_a_protocol_of_parts_keeps p0 true true _).1 h with ⟨-, e⟩ | ⟨-, i, e⟩
  · simp [APFPaper6.TiedGrid.wayRec, APFPaper6.TiedGrid.pairRec] at e
  · simp at e

/-- 6. Reading the first way's record at the tie on either side keeps exactly one record; the two
records differ; so the two ways of giving it a side bill the same. -/
theorem reading_either_side_of_the_first_way_at_the_tie_keeps_one_record (p0 : V3) :
    (∀ s : Bool, keptByFragments (Rec := Rec) keptFrag gOne
        (pairWord (APFPaper6.TiedGrid.pRead (0, 0) (Sum.inl (true, p0, s))).val
          (APFMark.Words.pOf APFMark.Inside.modulator
            (APFMark.Inside.marksAt APFMark.Inside.modulator ∅)).val).2 =
        {(Sum.inl (APFPaper6.TiedGrid.recOfDn (0, 0) (Sum.inl (true, p0, s))) : Rec gOne)}) ∧
      APFPaper6.TiedGrid.recOfDn (0, 0) (Sum.inl (true, p0, true)) ≠
        APFPaper6.TiedGrid.recOfDn (0, 0) (Sum.inl (true, p0, false)) := by
  refine ⟨fun s => ?_, ?_⟩
  · have hm : keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) APFMark.Words.keptFrag
        APFMark.Inside.modulator (APFMark.Words.pOf APFMark.Inside.modulator
          (APFMark.Inside.marksAt APFMark.Inside.modulator ∅)).val.2 = ∅ := the_marks_part_kept false
    rw [what_a_paired_word_keeps, a_grid_reading_protocol_keeps, hm]
    simp [inlE]
  · simp [APFPaper6.TiedGrid.recOfDn, APFPaper6.TiedGrid.wayRec, APFPaper6.TwoWaysGrid.recAt]

/-- 7. The one world meets every declared form, and at its occupant what can be found in turn from the
tie is wholly joint by the tie while the occupant keeps the tied pair's record and no record of either
way. -/
theorem the_one_world_meets_every_declared_form_and_its_tied_pair_is_joint_by_the_tie (C : NNReal)
    (hC : 1 ≤ C) (p0 : V3) :
    (SevenHold C (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC) p0 ∧
      APFB05.MarginalFloor (Context := Ctx) (D := Dist) (P := Pr) (R := Res) (Record := Rec)
        wholeRes calibration maint suff uses (fun _ _ => True)
        (fun g => ((cap C g : NNReal) : ℝ)) (fun _ => (1 : ℝ))) ∧
      WhollyJointByTheTie sideOfWay (foundInTurn (jointAtTheTie p0)) theTie Finset.univ
        (differ sideOfWay 0 1) ∧
      (Sum.inl (APFPaper6.TiedGrid.pairRec (0, 0) p0 false) : Rec gOne) ∈ maint gOne (pKeepOne p0) ∧
      ∀ (w : Bool) (c : GCtx) (p : V3) (s : Bool),
        (Sum.inl (APFPaper6.TiedGrid.wayRec w c p s) : Rec gOne) ∉ maint gOne (pKeepOne p0) :=
  ⟨the_one_world_meets_all_eight_declared_forms_in_every_context C hC p0,
    what_can_be_found_in_turn_from_the_tie_is_wholly_joint_by_the_tie p0,
    the_occupant_keeps_the_tied_pairs_record_and_no_record_of_either_way p0⟩

end APFOne.ByTheTie

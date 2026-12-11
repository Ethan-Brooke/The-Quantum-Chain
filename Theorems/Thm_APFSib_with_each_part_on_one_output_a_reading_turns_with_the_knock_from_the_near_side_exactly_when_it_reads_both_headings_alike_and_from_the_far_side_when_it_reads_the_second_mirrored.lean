/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_with_each_part_on_one_output_a_reading_turns_with_the_knock_from_the_near_side_exactly_when_it_reads_both_headings_alike_and_from_the_far_side_when_it_reads_the_second_mirrored
title: With each part on one output, a reading turns with the knock from the near side exactly when it reads
 both headings alike, and from the far side exactly when it reads the second heading mirrored
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 17:35 Pacific: "follow thread", to this seat's
 Next line: whether "both rings of a context are read alike" follows from something already ruled. A
 direction; not a ruling. ON FILE AND FOUND BY THE LOOKS: this seat's row 407 of this morning, statement 7,
 already gives it. Under H1, H2 and H3 a reading is the two outputs read as signs with one whole scale on
 each heading, so both headings are read alike. H2 and H3 are ruled since record 119 (call 23, the author,
 14:24). H1 stays a named condition. This seat's page and file of 17:26 listed "read alike" as not shown.
 That was a miss of work on file, the twenty-first, and it is corrected in the page that carries this file.
 Also on file and read: this seat's file of 3 December (the turn in place by the grid's unit goes with the
 turn to the next axis; the product by the unit from the far side does not, and a weight on a heading sees
 it), said of the supplied grid world. The builder's mirror of 19 November (mirrorZ) is imported.
status: PROVED, of SUPPLIED data, as row 407 is: this seat's unit ways and the grid's numbers of four whole
 parts. The conditions on a reading are named hypotheses, as in row 407. No definition is added.
statement: in words. A reading gives each unit way a number of four whole parts. H1: a way on a heading has
 nothing on the other heading's two parts. H3: each part reads one output.
 1. H1, H3 and "the reading of a knocked way is the product of the way's reading by the unit from the far
    side" hold exactly when the reading is the two outputs read as signs with one whole scale on each
    heading and the second heading's second output turned over. This is row 407's statement 7, mirrored.
 2. A reading that turns with the knock from the near side and from the far side has nothing on its last
    two parts.
 3. So a reading that keeps to its heading and turns with the knock from both sides reads nothing on the
    second heading.
 4. The signs of record turn with the knock from the near side. Mirrored in the last part they turn with it
    from the far side, and not from the near side.
note: What it shows. With row 407's statement 7: under H1 and H3, and with something read on the second
 heading, "turns with the knock from the near side" and "reads both headings alike" are one condition, and
 "from the far side" and "reads the second heading mirrored" are one condition (statements 1 to 3). So the
 ruled H2, which is typed with the turn in place from the near side, is what makes both rings read alike;
 and reading them alike is not a further thing to rule. WHAT IT DOES NOT SHOW. That the hand is a fact:
 with the product's factors written in the other order, the same ruling reads as the far side and gives the
 mirrored reading (this seat's file of 17:26). That H1 follows from anything. That the near side is picked
 out under the six ends: on the supplied grid world it is picked out by the turn to the next axis (the
 file of 3 December), which the walk under the ends does not reach. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_leads_L12_and_L16_a_reading_of_a_way_that_turns_with_the_knock_reads_the_reverse_as_minus_with_each_part_on_one_output_it_is_the_signs_up_to_scale_and_which_value_is_one_is_unseen
import Definitions.Def_APFPaper6_JoinedHands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.AlikeIsTheNearSide

open APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays

/-- **1. H1, H3 and the turn with the knock from the far side hold exactly when the reading is the two
outputs read as signs with one whole scale on each heading and the second heading's second output turned
over.** Row 407's statement 7, mirrored. -/
theorem with_each_part_on_one_output_a_reading_that_turns_with_the_knock_from_the_far_side_is_the_signs_with_one_whole_scale_on_each_heading_and_the_second_headings_second_output_turned_over
    (ν : UWay → Num4) :
    (((∀ a b, (ν (true, a, b)).y = 0 ∧ (ν (true, a, b)).z = 0) ∧
        (∀ a b, (ν (false, a, b)).r = 0 ∧ (ν (false, a, b)).x = 0)) ∧
      (∀ w, ν (knockU w) = qmul (ν w) ⟨0, 1, 0, 0⟩) ∧
      ((∀ a b b', (ν (true, a, b)).r = (ν (true, a, b')).r) ∧
        (∀ a a' b, (ν (true, a, b)).x = (ν (true, a', b)).x) ∧
        (∀ a b b', (ν (false, a, b)).y = (ν (false, a, b')).y) ∧
        (∀ a a' b, (ν (false, a, b)).z = (ν (false, a', b)).z))) ↔
    ∃ c d : ℤ, ∀ a b : Bool,
      ν (true, a, b) = ⟨c * signZ a, c * signZ b, 0, 0⟩ ∧
      ν (false, a, b) = ⟨0, 0, d * signZ a, -(d * signZ b)⟩ := by
  have far : ∀ q : Num4, mirrorZ (qmul q ⟨0, 1, 0, 0⟩) = turnInPlace ⟨0, 1, 0, 0⟩ (mirrorZ q) := by
    intro q
    ext <;> simp only [mirrorZ, turnInPlace, qmul] <;> ring
  constructor
  · rintro ⟨⟨h1t, h1f⟩, h2, h3r, h3x, h3y, h3z⟩
    have h2' : ∀ w, (fun w => mirrorZ (ν w)) (knockU w) =
        turnInPlace ⟨0, 1, 0, 0⟩ ((fun w => mirrorZ (ν w)) w) := by
      intro w
      show mirrorZ (ν (knockU w)) = turnInPlace ⟨0, 1, 0, 0⟩ (mirrorZ (ν w))
      rw [h2 w, far]
    obtain ⟨c, d, hcd⟩ :=
      (APFSib.TheOutputsReadAsSigns.with_each_part_on_one_output_a_reading_that_turns_with_the_knock_is_the_signs_with_one_whole_scale_on_each_heading
        (fun w => mirrorZ (ν w))).1
        ⟨⟨fun a b => ⟨(h1t a b).1, neg_eq_zero.mpr (h1t a b).2⟩, fun a b => ⟨(h1f a b).1, (h1f a b).2⟩⟩,
          h2',
          ⟨fun a b b' => h3r a b b', fun a a' b => h3x a a' b, fun a b b' => h3y a b b',
            fun a a' b => congrArg Neg.neg (h3z a a' b)⟩⟩
    refine ⟨c, d, fun a b => ⟨?_, ?_⟩⟩
    · have e := (hcd a b).1
      have er := congrArg Num4.r e
      have ex := congrArg Num4.x e
      have ey := congrArg Num4.y e
      have ez := congrArg Num4.z e
      simp only [mirrorZ] at er ex ey ez
      ext
      · exact er
      · exact ex
      · exact ey
      · exact neg_eq_zero.mp ez
    · have e := (hcd a b).2
      have er := congrArg Num4.r e
      have ex := congrArg Num4.x e
      have ey := congrArg Num4.y e
      have ez := congrArg Num4.z e
      simp only [mirrorZ] at er ex ey ez
      ext
      · exact er
      · exact ex
      · exact ey
      · show (ν (false, a, b)).z = -(d * signZ b)
        linarith
  · rintro ⟨c, d, h⟩
    refine ⟨⟨fun a b => ?_, fun a b => ?_⟩, ?_, fun a b b' => ?_, fun a a' b => ?_, fun a b b' => ?_,
      fun a a' b => ?_⟩
    · rw [(h a b).1]
      exact ⟨rfl, rfl⟩
    · rw [(h a b).2]
      exact ⟨rfl, rfl⟩
    · rintro ⟨hd, a, b⟩
      cases hd <;> cases a <;> cases b <;> (ext <;> simp [knockU, h, qmul, signZ])
    · rw [(h a b).1, (h a b').1]
    · rw [(h a b).1, (h a' b).1]
    · rw [(h a b).2, (h a b').2]
    · rw [(h a b).2, (h a' b).2]

/-- **2. A reading that turns with the knock from the near side and from the far side has nothing on its
last two parts.** -/
theorem a_reading_that_turns_with_the_knock_from_the_near_side_and_from_the_far_side_has_nothing_on_its_last_two_parts
    (ν : UWay → Num4) (hn : ∀ w, ν (knockU w) = turnInPlace ⟨0, 1, 0, 0⟩ (ν w))
    (hf : ∀ w, ν (knockU w) = qmul (ν w) ⟨0, 1, 0, 0⟩) (w : UWay) :
    (ν w).y = 0 ∧ (ν w).z = 0 := by
  have e := (hn w).symm.trans (hf w)
  have ey := congrArg Num4.y e
  have ez := congrArg Num4.z e
  simp only [turnInPlace, qmul] at ey ez
  constructor <;> linarith

/-- **3. So a reading that keeps to its heading and turns with the knock from both sides reads nothing on
the second heading.** -/
theorem so_a_reading_that_keeps_to_its_heading_and_turns_with_the_knock_from_both_sides_reads_nothing_on_the_second_heading
    (ν : UWay → Num4) (h1f : ∀ a b, (ν (false, a, b)).r = 0 ∧ (ν (false, a, b)).x = 0)
    (hn : ∀ w, ν (knockU w) = turnInPlace ⟨0, 1, 0, 0⟩ (ν w))
    (hf : ∀ w, ν (knockU w) = qmul (ν w) ⟨0, 1, 0, 0⟩) (a b : Bool) :
    ν (false, a, b) = ⟨0, 0, 0, 0⟩ := by
  obtain ⟨hy, hz⟩ :=
    a_reading_that_turns_with_the_knock_from_the_near_side_and_from_the_far_side_has_nothing_on_its_last_two_parts
      ν hn hf (false, a, b)
  ext
  · exact (h1f a b).1
  · exact (h1f a b).2
  · exact hy
  · exact hz

/-- **4. The signs of record turn with the knock from the near side. Mirrored in the last part they turn
with it from the far side, and not from the near side.** -/
theorem the_signs_of_record_turn_with_the_knock_from_the_near_side_and_mirrored_in_the_last_part_from_the_far_side_and_not_from_the_near :
    (∀ w, numU (knockU w) = turnInPlace ⟨0, 1, 0, 0⟩ (numU w)) ∧
      (∀ w, mirrorZ (numU (knockU w)) = qmul (mirrorZ (numU w)) ⟨0, 1, 0, 0⟩) ∧
      mirrorZ (numU (knockU (false, false, false))) ≠
        turnInPlace ⟨0, 1, 0, 0⟩ (mirrorZ (numU (false, false, false))) := by
  refine ⟨APFSib.TheOutputsReadAsSigns.the_two_outputs_read_as_signs_meet_the_three_conditions_and_each_way_has_weight_two.2.1,
    ?_, ?_⟩
  · rintro ⟨hd, a, b⟩
    cases hd <;> cases a <;> cases b <;> (ext <;> simp [numU, knockU, mirrorZ, qmul, signZ])
  · intro e
    have ey := congrArg Num4.y e
    simp [numU, knockU, mirrorZ, turnInPlace, qmul, signZ] at ey

end APFSib.AlikeIsTheNearSide

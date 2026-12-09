/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_two_ways_at_a_place_the_forms_of_K4_and_K5
title: Two ways at a place with marks, on a supplied joint: operations on one way act on the joint, commute with operations on the other, leave it as it was when they do nothing, share the common quarter turn, and every joint is a sum of pairs (the clauses K4 lists); an operation is fixed by what it does to the joint with a reference of the same type, and the makings share out the weight (clauses K5 lists); the mirror image is no such operation; and on the antisymmetric joint the two ways are on opposite sides of every mark
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 f970b9182e709d37f34b8badb1075ca22ac197cf18641e478e29451bacce34d0), kept in Old/ as
 Thm_APFPaper6_two_ways_at_a_place_the_forms_of_K4_and_K5_pre-restating_v189_2026-11-21.lean. No declaration
 is changed. THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not
 released.
 Changed in this header: the revision named on the inputs_revision line, which was 2026-11-18.3, and this
 entry. Nothing else.
 WHAT WAS INSTALLED SINCE 2026-11-18.3, in the words of the installed file (FOUNDATION_INPUTS revision
 2026-11-20.2, sha256 05c831bf6e786f168d9a9f0bb366b496388bd049960e9df3ca0acad8680d6252, revision_history,
 field "change"):
 - 2026-11-20.2: "Four items. (1) B06: after its first four sentences, six sentences are replaced by four and
 three are kept word for word, with amendment_20261120; the new sentences are: "To draw a distinction is to
 keep its record: each distinction has one record, the same in every protocol, and a protocol draws the
 distinction exactly when it keeps that record." "Every process pays epsilon for each record it keeps, and
 nothing else, where epsilon is positive and fixed by the context." "In every context some protocol draws no
 distinction." "The occupant draws exactly its family, and every part of that family is drawn alone by some
 protocol." (2) B03 is retired as an input and kept as a derived statement; its entry moves word for word to
 historical_identifiers. (3) B05 likewise. (4) B07a and B07b each gain a note,
 note_20261120_protocol_binding; their wording, scope and forms are unchanged. B01, B02 and B04 are
 unchanged. The commitments are six: B01, B02, B04, B06, B07a, B07b. These are the four items of proposed
 revision 2026-11-18.1, which was drafted against revision 2026-11-17.4 and never installed, drawn again on
 revision 2026-11-18.3 with one word changed: the third new sentence says "process" where it said "protocol".
 A first redrawing, proposed revision 2026-11-20.1, was not installed and is superseded by this one; no
 sentence of any commitment differs between the two."
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 48 modules of the two
 seats and the repository. Declared-input modules among them: Def_APF_B01_DeclaredInput. B01: unchanged since
 2026-11-18.3. 3 of the 48 are files of the two seats named for an input (Def_APFB.. or Thm_APFB..): drafts
 that type a sentence, a reading or a supplied world. This entry does not say that any of them is the form of
 an input.
 HOW TO READ THE REST OF THIS HEADER: it is left as written against revision 2026-11-18.3. Where it names
 2026-11-18.3 or an earlier revision as the one in force, counts eight commitments or eight declared forms,
 calls B03 or B05 an input, speaks of B06 by sentences as they then stood, or says that a wording or a
 revision now in the list above is proposed or not installed: that was so when it was written and is to be
 read against the list above.
 NOT SAID BY THIS ENTRY: that any theorem of this file follows from the inputs at revision 2026-11-20.2, or
 that a supplied world of this file is a world of them. Each theorem stands as before, on its named
 hypotheses or on its supplied world. The gate policy in force (2026-11-20.inputs.1, sha256
 5e9f3ec3cfa6c9a0a0b28549d13370c31ef78de38272ac6391efeac472f9a4aa) says of earlier acceptances: "immutable;
 dependency compatibility must be established separately; no stale-basis waiver". This entry establishes no
 such compatibility. Proposed revision 2026-11-20.3 is NOT installed. No lane; no claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As listed in Def_APFPaper6_TwoWaysAtAPlace. Imported from this seat's K4 files
 of 2026-11-13: commuting_extends_as_map. The author's ruling of 2026-11-19 18:17 HST (what is held
 sits between two places, and each end sees its turn the other way round), for the wording of the
 theorem on the mirror image; that theorem is not a typing of the ruling.
status: PROVED of a SUPPLIED joint. NOT RULED: nothing on file says what two things at a place hold. No
 declared input is consumed. The clauses of K4 and K5 are met as FORMS on this joint. K4 asks that the
 balanced product be derived from orientation preservation; here it is supplied. K5's positivity clause
 holds here for a plain reason: the operations act on the numbers themselves, and a weight is a sum of
 squares. No words, records or bills are built for two ways; the eight declared forms are not checked
 of two ways.
consumes_inputs: none.
statement:
 - (the_joint_of_two_numbers_is_the_K_layers_pair, the_common_quarter_turn_is_the_K_layers) the joint
   here is the K layer's joint of 2026-11-13, on whole coordinates.
 - (the_common_quarter_turn_of_either_way_is_that_of_the_joint) orientation-synchronized.
 - (an_operation_on_the_first_way_acts_on_a_pair, an_operation_on_the_second_way_acts_on_a_pair,
   operations_on_the_two_ways_commute, doing_nothing_to_a_way_leaves_the_joint,
   every_joint_is_a_sum_of_two_pairs) commuting, unital, generating.
 - (the_turn_is_an_operation_on_a_way, a_making_is_an_operation_on_a_way,
   the_turn_on_real_coordinates_is_the_turn, the_turn_extends_to_joints_by_the_K_layers_theorem,
   a_making_extends_to_joints_by_the_K_layers_theorem) the world's turn and makings are such
   operations, and extend to joints by the K layer's own theorem.
 - (an_operation_on_a_way_goes_with_the_common_quarter_turn,
   the_mirror_image_sees_the_common_turn_the_other_way_round,
   the_mirror_image_is_no_operation_on_one_way) the mirror image of pass 87 turns the common quarter
   turn the other way round, so it is not an operation on one way of a joint.
 - (an_operation_is_fixed_by_what_it_does_to_the_joint_with_a_reference,
   the_two_makings_share_out_the_weight_of_a_joint, the_turn_of_one_way_doubles_the_weight_of_a_joint,
   the_weight_of_a_joint_is_never_below_nought) the clauses K5 lists.
 - (the_antisymmetric_joint_is_antisymmetric, turning_both_ways_keeps_a_joint_antisymmetric,
   on_an_antisymmetric_joint_the_two_ways_are_on_opposite_sides,
   after_any_number_of_turns_of_both_the_two_ways_are_on_opposite_sides) on the antisymmetric joint,
   at every mark, after the first way gains a side the second can gain only the other side.
not claimed: that two things at a place hold such a joint; the balancing lemma; complete positivity in
 Paper 5's sense; how often. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_TwoWaysAtAPlace
import Definitions.Def_APFPaper6_MarkWorldEightKindsMirrorAndWeights
import Theorems.Thm_APFPaper5_K4_completeness_from_composition
import Theorems.Thm_APFPaper6_a_mark_and_a_making_at_a_place
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TwoWays

/-! ### The joint is the K layer's joint, on whole coordinates -/

theorem the_joint_of_two_numbers_is_the_K_layers_pair (a b : Num4) :
    jointOf (pairOf a b) =
      APFPaper5.K4.pair (heldOf a.r a.x a.y a.z) (heldOf b.r b.x b.y b.z) := by
  apply APFPaper5.K4.Joint.ext <;>
    simp only [jointOf, pairOf, cmul, APFPaper5.K4.pair, heldOf] <;> push_cast <;> ring

theorem the_common_quarter_turn_is_the_K_layers (J : Joint2) :
    jointOf (jquarter J) = APFPaper5.K4.jointQuarter (jointOf J) := by
  apply APFPaper5.K4.Joint.ext <;>
    simp only [jointOf, jquarter, quarter, APFPaper5.K4.jointQuarter] <;> push_cast <;> ring

/-! ### The clauses K4 lists -/

/-- Orientation-synchronized: the common quarter turn of either way is the common quarter turn of the
joint. -/
theorem the_common_quarter_turn_of_either_way_is_that_of_the_joint (a b : Num4) :
    pairOf (quarter a) b = jquarter (pairOf a b) ∧ pairOf a (quarter b) = jquarter (pairOf a b) := by
  constructor <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [pairOf, quarter, jquarter, cmul] <;> ring

/-- An operation on the first way of a pair is the pair with the operation done to the first number. -/
theorem an_operation_on_the_first_way_acts_on_a_pair (A B a b : Num4) :
    actFirst A B (pairOf a b) = pairOf (opOn A B a) b := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [actFirst, pairOf, opOn, cmul, nadd] <;> ring

/-- An operation on the second way of a pair is the pair with the operation done to the second
number. -/
theorem an_operation_on_the_second_way_acts_on_a_pair (A B a b : Num4) :
    actSecond A B (pairOf a b) = pairOf a (opOn A B b) := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [actSecond, pairOf, opOn, cmul, nadd] <;> ring

/-- Commuting: an operation on the first way and an operation on the second can be done in either
order. -/
theorem operations_on_the_two_ways_commute (A B A' B' : Num4) (J : Joint2) :
    actFirst A B (actSecond A' B' J) = actSecond A' B' (actFirst A B J) := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [actFirst, actSecond, opOn, cmul, nadd] <;> ring

/-- Unital: doing nothing to a way leaves the joint as it was. -/
theorem doing_nothing_to_a_way_leaves_the_joint (J : Joint2) :
    actFirst ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ J = J ∧ actSecond ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ J = J := by
  constructor <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [actFirst, actSecond, opOn, cmul, nadd] <;> ring

/-- Generating: every joint is a sum of two pairs. -/
theorem every_joint_is_a_sum_of_two_pairs (J : Joint2) :
    J = jadd (pairOf ⟨1, 0, 0, 0⟩ J.1) (pairOf ⟨0, 0, 1, 0⟩ J.2) := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [jadd, pairOf, cmul, nadd] <;> ring

/-! ### The world's turn and makings are such operations -/

theorem the_turn_is_an_operation_on_a_way (q : Num4) :
    MarkWorld.relay q = opOn ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, -1⟩ q := by
  ext <;> simp only [MarkWorld.relay, opOn, cmul, nadd] <;> ring

theorem a_making_is_an_operation_on_a_way (q : Num4) :
    MarkWorld.partOn true q = opOn ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ q ∧
      MarkWorld.partOn false q = opOn ⟨0, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ q := by
  constructor <;> ext <;> simp only [MarkWorld.partOn, opOn, cmul, nadd] <;> ring

theorem the_turn_on_real_coordinates_is_the_turn (q : Num4) :
    heldOf (MarkWorld.relay q).r (MarkWorld.relay q).x (MarkWorld.relay q).y (MarkWorld.relay q).z =
      relayH (heldOf q.r q.x q.y q.z) := by
  ext <;> simp only [heldOf, relayH, MarkWorld.relay] <;> push_cast <;> ring

/-- The turn extends to joints, by the K layer's own theorem of 2026-11-13: it is additive and
homogeneous and goes with the common quarter turn. -/
theorem the_turn_extends_to_joints_by_the_K_layers_theorem :
    APFPaper5.K4.ExtendsToJointMap relayH := by
  refine APFPaper5.K4.commuting_extends_as_map relayH ⟨fun x y => ?_, fun r x => ?_⟩ (fun h => ?_)
  · ext <;> simp only [relayH, APFPaper5.K3.add2] <;> ring
  · ext <;> simp only [relayH, APFPaper5.K3.smul2] <;> ring
  · ext <;> simp only [relayH, APFPaper5.K3.commonTurn] <;> ring

/-- A making extends to joints, by the same theorem. -/
theorem a_making_extends_to_joints_by_the_K_layers_theorem (s : Bool) :
    APFPaper5.K4.ExtendsToJointMap (partOnH s) := by
  refine APFPaper5.K4.commuting_extends_as_map (partOnH s) ⟨fun x y => ?_, fun r x => ?_⟩
    (fun h => ?_)
  · cases s <;> ext <;> simp only [partOnH, APFPaper5.K3.add2] <;> ring
  · cases s <;> ext <;> simp only [partOnH, APFPaper5.K3.smul2] <;> ring
  · cases s <;> ext <;> simp only [partOnH, APFPaper5.K3.commonTurn] <;> ring

/-! ### The mirror image -/

/-- An operation on a way goes with the common quarter turn. -/
theorem an_operation_on_a_way_goes_with_the_common_quarter_turn (A B q : Num4) :
    opOn A B (quarter q) = quarter (opOn A B q) := by
  ext <;> simp only [opOn, quarter, cmul, nadd] <;> ring

/-- The mirror image sees the common quarter turn the other way round. -/
theorem the_mirror_image_sees_the_common_turn_the_other_way_round (q : Num4) :
    MarkWorld.flipNum (quarter q) = nscale (-1) (quarter (MarkWorld.flipNum q)) := by
  ext <;> simp only [MarkWorld.flipNum, quarter, nscale] <;> ring

/-- So the mirror image is no operation on one way of a joint. -/
theorem the_mirror_image_is_no_operation_on_one_way :
    ¬ ∃ A B : Num4, ∀ q : Num4, MarkWorld.flipNum q = opOn A B q := by
  rintro ⟨A, B, h⟩
  have h1 := h (quarter ⟨1, 0, 0, 0⟩)
  rw [an_operation_on_a_way_goes_with_the_common_quarter_turn, ← h,
    the_mirror_image_sees_the_common_turn_the_other_way_round] at h1
  have h2 := congrArg Num4.z h1
  simp [MarkWorld.flipNum, quarter, nscale] at h2

/-! ### The clauses K5 lists -/

/-- Faithful on the joint with a reference of the same type: an operation on a way is fixed by what it
does to that joint. -/
theorem an_operation_is_fixed_by_what_it_does_to_the_joint_with_a_reference (A B A' B' : Num4)
    (h : actFirst A B choiJoint = actFirst A' B' choiJoint) : A = A' ∧ B = B' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have a1 := congrArg Num4.r h1
  have a2 := congrArg Num4.x h1
  have a3 := congrArg Num4.y h1
  have a4 := congrArg Num4.z h1
  have b1 := congrArg Num4.r h2
  have b2 := congrArg Num4.x h2
  have b3 := congrArg Num4.y h2
  have b4 := congrArg Num4.z h2
  simp only [actFirst, choiJoint, cmul, nadd] at a1 a2 a3 a4 b1 b2 b3 b4
  constructor <;> ext <;> linarith

/-- Normalization accounting: the two makings of the first way's mark share out the weight of a
joint. -/
theorem the_two_makings_share_out_the_weight_of_a_joint (J : Joint2) :
    jweight (gainFirst true J) + jweight (gainFirst false J) = jweight J := by
  simp only [jweight, gainFirst, weight]
  ring

/-- The turn of one way doubles the weight of a joint. -/
theorem the_turn_of_one_way_doubles_the_weight_of_a_joint (J : Joint2) :
    jweight (actFirst ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, -1⟩ J) = 2 * jweight J ∧
      jweight (actSecond ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, -1⟩ J) = 2 * jweight J := by
  constructor <;> simp only [jweight, actFirst, actSecond, opOn, cmul, nadd, weight] <;> ring

theorem the_weight_of_a_joint_is_never_below_nought (J : Joint2) : 0 ≤ jweight J := by
  simp only [jweight, weight]
  positivity

/-! ### The antisymmetric joint -/

theorem the_antisymmetric_joint_is_antisymmetric : IsAnti singlet :=
  ⟨1, 0, Or.inl one_ne_zero, by
    refine Prod.ext ?_ ?_ <;> ext <;> simp [jcmul, cmul, singlet]⟩

/-- Turning both ways onto the next axis keeps a joint antisymmetric. -/
theorem turning_both_ways_keeps_a_joint_antisymmetric (J : Joint2) (h : IsAnti J) :
    IsAnti (turnBoth J) := by
  obtain ⟨c1, c2, hc, rfl⟩ := h
  refine ⟨2 * c2, -2 * c1, ?_, ?_⟩
  · rcases hc with hc | hc
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · refine Prod.ext ?_ ?_ <;> ext <;>
      simp [turnBoth, actFirst, actSecond, opOn, jcmul, cmul, nadd, singlet] <;> ring

/-- On an antisymmetric joint, at the present mark: each side can be gained by the first way, and
after it gains a side the second way can gain the other side and not that one. -/
theorem on_an_antisymmetric_joint_the_two_ways_are_on_opposite_sides (J : Joint2) (h : IsAnti J)
    (s : Bool) :
    firstOpen s J ∧ secondOpen (!s) (gainFirst s J) ∧ ¬ secondOpen s (gainFirst s J) := by
  obtain ⟨c1, c2, hc, rfl⟩ := h
  cases s
  · refine ⟨?_, ?_, ?_⟩
    · show (cmul c1 c2 (⟨-1, 0, 0, 0⟩ : Num4)) ≠ ⟨0, 0, 0, 0⟩
      intro e
      have e1 := congrArg Num4.r e
      have e2 := congrArg Num4.x e
      simp [cmul] at e1 e2
      rcases hc with hc | hc <;> omega
    · show MarkWorld.SideOpen true (⟨0, 0, 0, 0⟩ : Num4) ∨
        MarkWorld.SideOpen true (cmul c1 c2 (⟨-1, 0, 0, 0⟩ : Num4))
      refine Or.inr ?_
      show c1 * (-1) - c2 * 0 ≠ 0 ∨ c1 * 0 + c2 * (-1) ≠ 0
      rcases hc with hc | hc
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · rintro (h1 | h1)
      · have h1' : (0 : ℤ) ≠ 0 ∨ (0 : ℤ) ≠ 0 := h1
        omega
      · have h1' : c1 * 0 - c2 * 0 ≠ 0 ∨ c1 * 0 + c2 * 0 ≠ 0 := h1
        omega
  · refine ⟨?_, ?_, ?_⟩
    · show (cmul c1 c2 (⟨0, 0, 1, 0⟩ : Num4)) ≠ ⟨0, 0, 0, 0⟩
      intro e
      have e1 := congrArg Num4.y e
      have e2 := congrArg Num4.z e
      simp [cmul] at e1 e2
      rcases hc with hc | hc <;> omega
    · show MarkWorld.SideOpen false (cmul c1 c2 (⟨0, 0, 1, 0⟩ : Num4)) ∨
        MarkWorld.SideOpen false (⟨0, 0, 0, 0⟩ : Num4)
      refine Or.inl ?_
      show c1 * 1 - c2 * 0 ≠ 0 ∨ c1 * 0 + c2 * 1 ≠ 0
      rcases hc with hc | hc
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · rintro (h1 | h1)
      · have h1' : c1 * 0 - c2 * 0 ≠ 0 ∨ c1 * 0 + c2 * 0 ≠ 0 := h1
        omega
      · have h1' : (0 : ℤ) ≠ 0 ∨ (0 : ℤ) ≠ 0 := h1
        omega

/-- At every mark: after any number of turns of both ways, on the antisymmetric joint, after the first
way gains a side the second can gain the other side and not that one. -/
theorem after_any_number_of_turns_of_both_the_two_ways_are_on_opposite_sides (n : ℕ) (s : Bool) :
    firstOpen s (turnBoth^[n] singlet) ∧
      secondOpen (!s) (gainFirst s (turnBoth^[n] singlet)) ∧
      ¬ secondOpen s (gainFirst s (turnBoth^[n] singlet)) := by
  have h : IsAnti (turnBoth^[n] singlet) := by
    induction n with
    | zero => exact the_antisymmetric_joint_is_antisymmetric
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact turning_both_ways_keeps_a_joint_antisymmetric _ ih
  exact on_an_antisymmetric_joint_the_two_ways_are_on_opposite_sides _ h s

end APFPaper6.TwoWays

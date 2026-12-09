/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper5_K4_two_numbers_with_no_shared_turn_meet_all_but_the_first_order_clause
title: The small joint with no shared quarter turn meets commuting and generating, and fails the first-order clause and the one-number condition; its two quarter turns are neither one nor opposite
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 954f5fbeac4d1665674b2c096f1b893d0e01e6a1c2d33a00dc454b6cf90f629a), kept in Old/ as
 Thm_APFPaper5_K4_two_numbers_with_no_shared_turn_meet_all_but_the_first_order_clause_pre-restating_v189_2026-11-21.lean.
 No declaration is changed. THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not
 reviewed, not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 2 modules of the two
 seats and the repository. None of them is a declared-input module (a module named
 Def_APF_B.._DeclaredInput..), so its code uses no declared form of an input and none of B03 or B05.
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
source: CONSULTED FIRST. As listed in
 Thm_APFPaper5_K4_one_shared_quarter_turn_from_the_first_order_clause_at_one_joint_state and in
 Def_APFPaper5_K4_TwoNumbersWithNoSharedTurn.
status: PROVED of a SUPPLIED model built to fail. It shows that the first-order clause (pass 91) and
 the one-number condition (pass 90) cannot be dropped from their theorems: the other hypotheses hold
 here and the conclusion does not. No declared input is consumed.
consumes_inputs: none.
statement:
 - (the_two_turns_of_the_small_joint, each_turn_of_the_small_joint_is_an_operation) each quarter turn
   is additive, homogeneous, taken twice the reverse; the two go with each other and are operations.
 - (everything_in_the_small_joint_is_built_from_its_start) generating.
 - (the_two_turns_of_the_small_joint_are_neither_one_nor_opposite) the conclusion fails.
 - (an_eighth_turn_of_both_is_not_first_order_on_the_small_joint) the first-order clause fails at the
   start.
 - (no_operation_of_the_small_joint_leaves_one_two_part_number) the third condition of pass 90 fails.
not claimed: that any composite is this joint; anything of the two-sheet carrier of 2026-11-13 beyond
 this corner. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper5_K4_TwoNumbersWithNoSharedTurn
import Definitions.Def_APFPaper5_K3_FirstOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper5.K4

theorem the_two_turns_of_the_small_joint :
    (∀ x : Apart, apartTurn1 (apartTurn1 x) = -x) ∧ (∀ x : Apart, apartTurn2 (apartTurn2 x) = -x) ∧
      (∀ x y : Apart, apartTurn1 (x + y) = apartTurn1 x + apartTurn1 y) ∧
      (∀ x y : Apart, apartTurn2 (x + y) = apartTurn2 x + apartTurn2 y) ∧
      (∀ (c : ℝ) (x : Apart), apartTurn1 (c • x) = c • apartTurn1 x) ∧
      (∀ (c : ℝ) (x : Apart), apartTurn2 (c • x) = c • apartTurn2 x) ∧
      (∀ x : Apart, apartTurn1 (apartTurn2 x) = apartTurn2 (apartTurn1 x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    ext <;> simp [apartTurn1]
  · intro x
    ext <;> simp [apartTurn2]
  · intro x y
    ext <;> simp [apartTurn1] <;> ring
  · intro x y
    ext <;> simp [apartTurn2] <;> ring
  · intro c x
    ext <;> simp [apartTurn1]
  · intro c x
    ext <;> simp [apartTurn2]
  · intro x
    ext <;> simp [apartTurn1, apartTurn2]

theorem each_turn_of_the_small_joint_is_an_operation :
    IsApartOp apartTurn1 ∧ IsApartOp apartTurn2 := by
  obtain ⟨_, _, a1, a2, s1, s2, c⟩ := the_two_turns_of_the_small_joint
  exact ⟨⟨a1, s1, fun _ => rfl, fun x => (c x).symm⟩, ⟨a2, s2, fun x => c x, fun _ => rfl⟩⟩

/-- Everything in the small joint is built from its start by operations, adding and multiples. -/
theorem everything_in_the_small_joint_is_built_from_its_start (R : Apart → Prop)
    (he : R apartStart) (hop : ∀ F : Apart → Apart, IsApartOp F → ∀ x : Apart, R x → R (F x))
    (hadd : ∀ x y : Apart, R x → R y → R (x + y))
    (hsmul : ∀ (c : ℝ) (x : Apart), R x → R (c • x)) (x : Apart) : R x := by
  obtain ⟨op1, op2⟩ := each_turn_of_the_small_joint_is_an_operation
  have e1 : R (apartTurn1 apartStart) := hop apartTurn1 op1 _ he
  have e2 : R (apartTurn2 apartStart) := hop apartTurn2 op2 _ he
  have e12 : R (apartTurn1 (apartTurn2 apartStart)) := hop apartTurn1 op1 _ e2
  have hx : x = x.1 • apartStart + x.2.1 • apartTurn1 apartStart +
      x.2.2.1 • apartTurn2 apartStart + x.2.2.2 • apartTurn1 (apartTurn2 apartStart) := by
    ext <;> simp [apartStart, apartTurn1, apartTurn2]
  rw [hx]
  exact hadd _ _ (hadd _ _ (hadd _ _ (hsmul _ _ he) (hsmul _ _ e1)) (hsmul _ _ e2))
    (hsmul _ _ e12)

/-- The two quarter turns of the small joint are neither one nor opposite. -/
theorem the_two_turns_of_the_small_joint_are_neither_one_nor_opposite :
    apartTurn2 apartStart ≠ apartTurn1 apartStart ∧
      apartTurn2 apartStart ≠ -(apartTurn1 apartStart) := by
  constructor
  · intro h
    have k := congrArg (fun v : Apart => v.2.1) h
    norm_num [apartTurn1, apartTurn2, apartStart] at k
  · intro h
    have k := congrArg (fun v : Apart => v.2.1) h
    norm_num [apartTurn1, apartTurn2, apartStart] at k

/-- An eighth turn of both is not first order on the small joint, at its start. -/
theorem an_eighth_turn_of_both_is_not_first_order_on_the_small_joint :
    ¬ APFPaper5.K3.FirstOrder
      (fun v : Apart => v + apartTurn1 v + apartTurn2 v + apartTurn1 (apartTurn2 v)) apartStart := by
  rintro ⟨α, β, h⟩
  have a := congrArg (fun v : Apart => v.2.1) h
  have b := congrArg (fun v : Apart => v.2.2.2) h
  norm_num [apartTurn1, apartTurn2, apartStart] at a b
  linarith

/-- No operation of the small joint leaves its start and leaves of anything one two-part number. -/
theorem no_operation_of_the_small_joint_leaves_one_two_part_number :
    ¬ ∃ P : Apart → Apart, IsApartOp P ∧ P apartStart = apartStart ∧
      ∀ x : Apart, ∃ a b : ℝ, P x = a • apartStart + b • apartTurn1 apartStart := by
  rintro ⟨P, ⟨_, _, _, hP2⟩, hPe, hP⟩
  obtain ⟨a, b, hab⟩ := hP (apartTurn2 apartStart)
  have k := hP2 apartStart
  rw [hPe, hab] at k
  have t := congrArg (fun v : Apart => v.2.2.1) k
  norm_num [apartTurn1, apartTurn2, apartStart] at t

end APFPaper5.K4

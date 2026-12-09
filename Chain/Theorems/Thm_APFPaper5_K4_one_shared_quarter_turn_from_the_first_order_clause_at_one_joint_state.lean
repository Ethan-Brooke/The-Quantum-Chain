/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper5_K4_one_shared_quarter_turn_from_the_first_order_clause_at_one_joint_state
title: On any joint carrier of two things: if the two quarter turns go with each other and with every operation, everything held is built from one joint state, and at that state an eighth turn of both is first order, then the two quarter turns are one, the same way round or the other
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 590ad2e0837837e931d3d788d0cb51b313d1ada3770f61921fd1fe3dbd85a0f8), kept in Old/ as
 Thm_APFPaper5_K4_one_shared_quarter_turn_from_the_first_order_clause_at_one_joint_state_pre-restating_v189_2026-11-21.lean.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 1 module of the two seats
 and the repository. None of them is a declared-input module (a module named Def_APF_B.._DeclaredInput..), so
 its code uses no declared form of an input and none of B03 or B05.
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
source: CONSULTED FIRST. The author's word of 2026-11-20 07:02 HST: "Proceed", to this seat's "the lead
 I would try next is K3 said of the pair". Def_APFPaper5_K3_FirstOrder (2026-11-12): the first-order
 clause, a NAMED HYPOTHESIS of the K layer by the author's ruling of 2026-11-12, plain reading "a held
 relation is fixed by its present number and its rate". Paper 5 Technical Supplement v7.33, lines
 1615 to 1660 (the minimum complete bipolar first-jet carrier; the elementary occupied zipper sector,
 clause Z2), read on the build machine. This seat's Thm_APFPaper5_K4_two_sheets of 2026-11-13, which
 has the same conclusion for a general turn of both under a hypothesis of independence, and
 Thm_APFPaper5_K4_one_shared_quarter_turn_from_one_number_after_both_gain_a_side (pass 90), whose third
 hypothesis this one replaces.
status: PROVED, general. No joint is put in. CONDITIONAL on its hypotheses. The first-order clause is
 used at ONE joint state, for ONE turn: an eighth turn of each thing, written v + J1 v + J2 v +
 J1 (J2 v). That the clause is said of what two things hold together is this seat's reading and is
 NOT RULED. No declared input is consumed.
consumes_inputs: none.
statement:
 - (a_state_and_its_quarter_turn_are_independent) a state that is not nought and its quarter turn
   have no real combination that is nought but the empty one.
 - (where_an_eighth_turn_of_both_is_first_order_the_two_turns_are_one_or_opposite) J1 and J2 commuting
   quarter turns. If the eighth turn of both is first order at e, then J2 e is J1 e or its opposite.
 - (one_shared_quarter_turn_from_the_first_order_clause_at_one_joint_state) with J1 and J2 going with
   every operation and everything built from e, J2 is J1 everywhere or its opposite everywhere.
not claimed: that composites at an interface meet the hypotheses; that the first-order clause is said
 of two things together; which of the two ways round; any K. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper5_K3_FirstOrder
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
namespace APFPaper5.K4

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- A state that is not nought and its quarter turn are independent. -/
theorem a_state_and_its_quarter_turn_are_independent (J : V → V)
    (hJ : ∀ x : V, J (J x) = -x) (hadd : ∀ x y : V, J (x + y) = J x + J y)
    (hh : ∀ (c : ℝ) (x : V), J (c • x) = c • J x) (x : V) (hx : x ≠ 0) (p q : ℝ)
    (h : p • x + q • J x = 0) : p = 0 ∧ q = 0 := by
  have hz : J 0 = 0 := by
    have k := hh 0 x
    rwa [zero_smul, zero_smul] at k
  have h2 : p • J x - q • x = 0 := by
    have k := congrArg J h
    rw [hadd, hh, hh, hJ, hz] at k
    linear_combination (norm := module) k
  have key : (p * p + q * q) • x = 0 := by
    linear_combination (norm := module) p • h - q • h2
  have hc : p * p + q * q = 0 := by
    by_contra hne
    apply hx
    calc x = (p * p + q * q)⁻¹ • ((p * p + q * q) • x) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = 0 := by rw [key, smul_zero]
  have hp : p * p = 0 := by linarith [mul_self_nonneg p, mul_self_nonneg q]
  have hq : q * q = 0 := by linarith [mul_self_nonneg p, mul_self_nonneg q]
  exact ⟨mul_self_eq_zero.mp hp, mul_self_eq_zero.mp hq⟩

/-- Where an eighth turn of both things is first order, the two quarter turns are one or opposite. -/
theorem where_an_eighth_turn_of_both_is_first_order_the_two_turns_are_one_or_opposite
    (J1 J2 : V → V)
    (h1 : ∀ x : V, J1 (J1 x) = -x) (h1add : ∀ x y : V, J1 (x + y) = J1 x + J1 y)
    (h1h : ∀ (c : ℝ) (x : V), J1 (c • x) = c • J1 x)
    (h2 : ∀ x : V, J2 (J2 x) = -x) (h2add : ∀ x y : V, J2 (x + y) = J2 x + J2 y)
    (h2h : ∀ (c : ℝ) (x : V), J2 (c • x) = c • J2 x)
    (hcomm : ∀ x : V, J1 (J2 x) = J2 (J1 x)) (e : V)
    (hfo : APFPaper5.K3.FirstOrder (fun v : V => v + J1 v + J2 v + J1 (J2 v)) e) :
    J2 e = J1 e ∨ J2 e = -(J1 e) := by
  have n1 : ∀ x : V, J1 (-x) = -(J1 x) := by
    intro x
    have k := h1h (-1) x
    rwa [neg_one_smul, neg_one_smul] at k
  have hc' : ∀ x : V, J2 (J1 x) = J1 (J2 x) := fun x => (hcomm x).symm
  obtain ⟨α, β, h⟩ := hfo
  have h0 : (e + J1 e + J2 e + J1 (J2 e)) + J1 (e + J1 e + J2 e + J1 (J2 e)) +
      J2 (e + J1 e + J2 e + J1 (J2 e)) + J1 (J2 (e + J1 e + J2 e + J1 (J2 e))) =
      α • e + β • (e + J1 e + J2 e + J1 (J2 e)) := h
  have hTT : (e + J1 e + J2 e + J1 (J2 e)) + J1 (e + J1 e + J2 e + J1 (J2 e)) +
      J2 (e + J1 e + J2 e + J1 (J2 e)) + J1 (J2 (e + J1 e + J2 e + J1 (J2 e))) =
      (4 : ℝ) • J1 (J2 e) := by
    simp only [h1add, h2add, hc', h1, h2, n1, neg_neg]
    module
  rw [hTT] at h0
  have hΦ : (4 : ℝ) • e = α • J1 (J2 e) + β • (J1 (J2 e) + -(J2 e) + -(J1 e) + e) := by
    have k := congrArg (fun v : V => J1 (J2 v)) h0
    simp only [h1add, h2add, h1h, h2h, hc', h1, h2, n1, neg_neg] at k
    linear_combination (norm := module) k
  have i : (α + 2 * β - 4) • (e + J1 (J2 e)) = 0 := by
    linear_combination (norm := module) (-1 : ℝ) • h0 - hΦ
  have jx : J1 (e - J1 (J2 e)) = J1 e + J2 e := by
    rw [sub_eq_add_neg, h1add, n1, h1, neg_neg]
  have ii : (α + 4) • (e - J1 (J2 e)) + (2 * β) • J1 (e - J1 (J2 e)) = 0 := by
    rw [jx]
    linear_combination (norm := module) hΦ - h0
  by_cases hx : e - J1 (J2 e) = 0
  · right
    have he : e = J1 (J2 e) := sub_eq_zero.mp hx
    have k := congrArg J1 he
    rw [h1] at k
    rw [k, neg_neg]
  · left
    obtain ⟨ha, hb⟩ := a_state_and_its_quarter_turn_are_independent J1 h1 h1add h1h _ hx _ _ ii
    have hα : α = -4 := by linarith
    have hβ : β = 0 := by linarith
    rw [hα, hβ] at i
    have i2 : (-8 : ℝ) • (e + J1 (J2 e)) = 0 := by
      linear_combination (norm := module) i
    have hy : e + J1 (J2 e) = 0 := by
      calc e + J1 (J2 e) = (-8 : ℝ)⁻¹ • ((-8 : ℝ) • (e + J1 (J2 e))) := by
            rw [smul_smul, inv_mul_cancel₀ (by norm_num : (-8 : ℝ) ≠ 0), one_smul]
        _ = 0 := by rw [i2, smul_zero]
    have he : e = -(J1 (J2 e)) := eq_neg_of_add_eq_zero_left hy
    have k := congrArg J1 he
    rw [n1, h1, neg_neg] at k
    exact k.symm

/-- One shared quarter turn, the same way round or the other, from the first-order clause at one joint
state: the two quarter turns go with each other and with every operation, everything held is built
from one joint state, and at that state an eighth turn of both is first order. -/
theorem one_shared_quarter_turn_from_the_first_order_clause_at_one_joint_state
    (IsOp : (V → V) → Prop) (J1 J2 : V → V) (e : V)
    (h1 : ∀ x : V, J1 (J1 x) = -x) (h1add : ∀ x y : V, J1 (x + y) = J1 x + J1 y)
    (h1h : ∀ (c : ℝ) (x : V), J1 (c • x) = c • J1 x)
    (h2 : ∀ x : V, J2 (J2 x) = -x) (h2add : ∀ x y : V, J2 (x + y) = J2 x + J2 y)
    (h2h : ∀ (c : ℝ) (x : V), J2 (c • x) = c • J2 x)
    (hcomm : ∀ x : V, J1 (J2 x) = J2 (J1 x))
    (hoph : ∀ F : V → V, IsOp F → ∀ (c : ℝ) (x : V), F (c • x) = c • F x)
    (hc1 : ∀ F : V → V, IsOp F → ∀ x : V, J1 (F x) = F (J1 x))
    (hc2 : ∀ F : V → V, IsOp F → ∀ x : V, J2 (F x) = F (J2 x))
    (hgen : ∀ R : V → Prop, R e → (∀ F : V → V, IsOp F → ∀ x : V, R x → R (F x)) →
      (∀ x y : V, R x → R y → R (x + y)) → (∀ (c : ℝ) (x : V), R x → R (c • x)) → ∀ x : V, R x)
    (hfo : APFPaper5.K3.FirstOrder (fun v : V => v + J1 v + J2 v + J1 (J2 v)) e) :
    (∀ x : V, J2 x = J1 x) ∨ (∀ x : V, J2 x = -(J1 x)) := by
  rcases where_an_eighth_turn_of_both_is_first_order_the_two_turns_are_one_or_opposite J1 J2 h1
    h1add h1h h2 h2add h2h hcomm e hfo with he | he
  · left
    apply hgen (fun x => J2 x = J1 x) he
    · intro F hF x hx
      show J2 (F x) = J1 (F x)
      rw [hc2 F hF x, hx, hc1 F hF x]
    · intro x y hx hy
      show J2 (x + y) = J1 (x + y)
      rw [h2add, h1add, hx, hy]
    · intro c x hx
      show J2 (c • x) = J1 (c • x)
      rw [h2h, h1h, hx]
  · right
    apply hgen (fun x => J2 x = -(J1 x)) he
    · intro F hF x hx
      show J2 (F x) = -(J1 (F x))
      have nF : F (-(J1 x)) = -(F (J1 x)) := by
        have k := hoph F hF (-1) (J1 x)
        rwa [neg_one_smul, neg_one_smul] at k
      rw [hc2 F hF x, hx, nF, hc1 F hF x]
    · intro x y hx hy
      show J2 (x + y) = -(J1 (x + y))
      rw [h2add, h1add, hx, hy, neg_add]
    · intro c x hx
      show J2 (c • x) = -(J1 (c • x))
      rw [h2h, h1h, hx, smul_neg]

end APFPaper5.K4

/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_a_round_order_has_far_single_steps
title: On whole spots ordered by the round cone, the spot five later, three along and four up has nothing between it and the start: it is a single step, on the cone, and seven hops long; so a round order on a grid is not an order of records handed on between neighbours
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 44051ebbd7baf40dfba41075f61a0a7baf7699d1c7763cc247afa95e5ca4a25b), kept in Old/ as
 Thm_APFPaper6_a_round_order_has_far_single_steps_pre-restating_v189_2026-11-21.lean. No declaration is
 changed. THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 5 modules of the two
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
source: Def_APFPaper6_RoundCone (Spot and its order); Def_APFPaper6_OrderCone and
 Thm_APFPaper6_cone_from_the_order (pass 55: a single step is on the cone);
 Thm_APFPaper6_far_takes_records and Thm_APFPaper6_hop_cone_on_a_grid_is_not_round (pass 56: a record
 handed on between neighbours goes one hop a record; three-and-four is seven hops). Paper 6 v3.20, the
 manifold section ("gauge dynamics gives inter-locus connectivity (microcausality)"). Bombelli, Henson and
 Sorkin, arXiv gr-qc/0605006, abstract and conclusion as returned by a web search on 2026-11-19, the paper
 NOT read.
consumes_inputs: none. SUPPLIED: spots at whole numbers; the order "not earlier, and at least as late as
 far".
statement: (spot_le_iff) the order, spelled out. (three_four_five_bound) for whole x, y and t at least
 nothing with x squared and y squared at most t squared, three x and four y are at most five t.
 (nothing_is_between_the_start_and_five_three_four) a spot after the start and before (5; 3, 4) is one of
 the two. (five_three_four_is_a_single_step) so (5; 3, 4) covers the start.
 (and_it_is_on_the_cone) by pass 55 it is on the cone of the start.
 (a_round_order_has_a_single_step_seven_hops_long) and (3, 4) is not six hops or fewer from the start.
 (one_hop_each_way_is_outside_the_round_cone) one record later, one along and one up is not after the
 start; two later it is.
reading: pass 56 got the rate from one thing: a record is handed on only to a neighbour. A round cone on
 whole numbers breaks that. Its single steps, the ones with nothing between, reach as far as the whole
 pairs go. So on a grid one may have neighbours or a round cone and not both. One witness is typed; the
 general statement for every whole pair is not.
not_claimed: that spots are at whole numbers; the same for every whole pair (it needs the pair to share no
 factor; not typed); anything about arrangements that are not grids.
-/
import Definitions.Def_APFPaper6_RoundCone
import Definitions.Def_APFPaper6_OrderCone
import Definitions.Def_APFPaper6_JointRecordOrder
import Theorems.Thm_APFPaper6_cone_from_the_order
import Theorems.Thm_APFPaper6_hop_cone_on_a_grid_is_not_round
import Mathlib.Order.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.RoundCone

open APFPaper6.OrderCone APFPaper6.JointRecords

theorem spot_le_iff (a b : Spot) :
    a ≤ b ↔ 0 ≤ b.t - a.t ∧ (b.x - a.x) ^ 2 + (b.y - a.y) ^ 2 ≤ (b.t - a.t) ^ 2 :=
  Iff.rfl

theorem three_four_five_bound (x y t : ℤ) (ht : 0 ≤ t) (h : x ^ 2 + y ^ 2 ≤ t ^ 2) :
    3 * x + 4 * y ≤ 5 * t := by
  by_contra hcon
  have hlt : 5 * t < 3 * x + 4 * y := lt_of_not_ge hcon
  have h1 : (5 * t) ^ 2 < (3 * x + 4 * y) ^ 2 := by nlinarith
  have h2 : (3 * x + 4 * y) ^ 2 + (4 * x - 3 * y) ^ 2 = 25 * (x ^ 2 + y ^ 2) := by ring
  nlinarith [sq_nonneg (4 * x - 3 * y)]

theorem nothing_is_between_the_start_and_five_three_four (p : Spot)
    (h1 : (⟨0, 0, 0⟩ : Spot) ≤ p) (h2 : p ≤ (⟨5, 3, 4⟩ : Spot)) :
    p = ⟨0, 0, 0⟩ ∨ p = ⟨5, 3, 4⟩ := by
  rw [spot_le_iff] at h1 h2
  dsimp only at h1 h2
  obtain ⟨ht0, hA⟩ := h1
  obtain ⟨ht5, hB⟩ := h2
  simp only [sub_zero] at ht0 hA
  have b1 := three_four_five_bound p.x p.y p.t ht0 hA
  have b2 := three_four_five_bound (3 - p.x) (4 - p.y) (5 - p.t) ht5 hB
  have hs : 3 * p.x + 4 * p.y = 5 * p.t := by linarith
  have hs2 : (3 * p.x + 4 * p.y) ^ 2 = (5 * p.t) ^ 2 := by rw [hs]
  have hid : (3 * p.x + 4 * p.y) ^ 2 + (4 * p.x - 3 * p.y) ^ 2 = 25 * (p.x ^ 2 + p.y ^ 2) := by ring
  have hr : (4 * p.x - 3 * p.y) ^ 2 = 0 :=
    le_antisymm (by nlinarith) (sq_nonneg _)
  have hr' : 4 * p.x - 3 * p.y = 0 := by simpa using hr
  have hcases : (p.t = 0 ∧ p.x = 0 ∧ p.y = 0) ∨ (p.t = 5 ∧ p.x = 3 ∧ p.y = 4) := by omega
  rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · left
    ext <;> assumption
  · right
    ext <;> assumption

/-- Five later, three along and four up is a single step from the start. -/
theorem five_three_four_is_a_single_step : (⟨0, 0, 0⟩ : Spot) ⋖ (⟨5, 3, 4⟩ : Spot) := by
  have hle : (⟨0, 0, 0⟩ : Spot) ≤ (⟨5, 3, 4⟩ : Spot) := by
    rw [spot_le_iff]
    norm_num
  have hne : (⟨0, 0, 0⟩ : Spot) ≠ (⟨5, 3, 4⟩ : Spot) := by
    intro h
    have ht := congrArg Spot.t h
    norm_num at ht
  refine ⟨lt_of_le_of_ne hle hne, ?_⟩
  intro c hac hcb
  rcases nothing_is_between_the_start_and_five_three_four c hac.le hcb.le with h | h
  · rw [h] at hac
    exact lt_irrefl _ hac
  · rw [h] at hcb
    exact lt_irrefl _ hcb

theorem and_it_is_on_the_cone : OnCone (⟨0, 0, 0⟩ : Spot) (⟨5, 3, 4⟩ : Spot) :=
  onCone_of_covBy five_three_four_is_a_single_step

/-- A round order on a grid has a single step seven hops long. -/
theorem a_round_order_has_a_single_step_seven_hops_long :
    (⟨0, 0, 0⟩ : Spot) ⋖ (⟨5, 3, 4⟩ : Spot) ∧
      ¬ AtMostHops 6 (((0 : ℤ), (0 : ℤ)) : ℤ × ℤ) ((3 : ℤ), (4 : ℤ)) :=
  ⟨five_three_four_is_a_single_step, the_slant_is_seven_hops.2⟩

theorem one_hop_each_way_is_outside_the_round_cone :
    ¬ (⟨0, 0, 0⟩ : Spot) ≤ (⟨1, 1, 1⟩ : Spot) ∧ (⟨0, 0, 0⟩ : Spot) ≤ (⟨2, 1, 1⟩ : Spot) := by
  constructor
  · rw [spot_le_iff]
    norm_num
  · rw [spot_le_iff]
    norm_num

end APFPaper6.RoundCone

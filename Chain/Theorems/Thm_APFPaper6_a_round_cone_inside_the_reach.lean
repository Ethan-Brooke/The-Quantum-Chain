/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_a_round_cone_inside_the_reach
title: On a square grid no quantity of the second degree is nothing exactly on the edge of what the hops can reach; the largest round cone that lies inside the reach has half the square of the hop rate; and the hop count has no second difference across a quarter of the grid
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 c5647ecbfbd4b1009fd15613b4b666fa001a9e71263cb63c4c80834ad09b88eb), kept in Old/ as
 Thm_APFPaper6_a_round_cone_inside_the_reach_pre-restating_v189_2026-11-21.lean. No declaration is changed.
 THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
source: Def_APFPaper6_JointRecordOrder (AtMostHops); Def_APFPaper6_RoundCone (hopCount);
 Thm_APFPaper6_hop_cone_on_a_grid_is_not_round (pass 56). Paper 6 Supplement v2.26:923-943 (the correlation
 cost is a least cost over paths; a path between different configurations "must traverse at least one
 admissibility-gap crossing of cost" at least the floor; costs add along a path) and 955-962 (the metric
 is "the Hessian of" the cost "with respect to velocity"). Paper 9 v3.8:1906-1930 and its Technical
 Supplement v1.1:2091-2118 (read on the build machine 2026-11-19): with finite coordination throughput
 "tangent directions separate into causally admissible, null-boundary, and unreachable classes"; the
 signed comparison gate asks for a two-homogeneous function that "has null set equal to the boundary of
 the finite-coordination cone", and "If this Hessian is independent of v" it is a Lorentzian bilinear
 form; status of the Lorentzian comparison structure there: open or conditional. Supplement 541:
 "Weighted $\ell_1$ ledgers remain Finsler." FOUNDATION_INPUTS 2026-11-18.3, B06: "Epsilon
 is the unit of the occupant: each record it keeps costs epsilon" (quoted; not consumed). A standard
 bound for wave schemes on a square mesh (stable only up to one over root two of a mesh step a time
 step), from a returned web excerpt on 2026-11-19 (Stanford CCRMA pages; not read further).
consumes_inputs: none. SUPPLIED: a square grid; a round disc with a rational squared rate.
statement: (nothing_of_the_second_degree_vanishes_just_on_the_edge_of_the_diamond) a quantity of the second
 degree in a time and two places that is nothing at every point exactly t hops from the start at time t
 has all six of its numbers nothing. (a_round_disc_of_half_the_square_fits_the_diamond) a whole point whose squared distance, doubled,
 is at most n squared is at most n hops from the start. (no_faster_round_disc_fits) if every point of the
 slant inside the round disc of squared rate num over den is inside the diamond, then twice num is at
 most den. (the_hop_count_is_flat_across) in the quarter where both numbers are at least nothing, one
 more along and one more up count the same. (the_hop_count_has_no_second_difference_across) and one step
 either way across leaves the count where it was.
reading: Paper 9's signed gate asks two things of the cone: that it be the edge of what finite throughput
 can reach, and, on its quadratic branch, that a second-degree quantity vanish exactly there. On a square
 grid with hops the two cannot both hold. In one direction of space they can (passes 55 and 56: the
 interval is nothing exactly on the hops). So with two directions and a square grid either the cone is
 not the edge of the reach, or it is not quadratic, or the contexts are not so arranged. Next, if the
 cone of light is round and nothing passes outside what the hops can reach, its rate is at
 most 0.707 of a hop a record with two directions of space. (With three the same argument gives one over
 root three; not typed.) And a cost that is a count of crossings has nothing of the second order across
 a quarter of the grid, so the second derivative Paper 6's Supplement takes for its metric is degenerate
 for such a cost. A second-order quantity has to come from somewhere other than the least count.
not_claimed: that the cone of light is round at the grid; that it sits at the largest round rate; that
 Paper 6's cost is a count (its smooth regime H1 is what its proof names); three dimensions.
-/
import Definitions.Def_APFPaper6_JointRecordOrder
import Definitions.Def_APFPaper6_RoundCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.Ways

open APFPaper6.JointRecords APFPaper6.RoundCone

/-- No quantity of the second degree is nothing exactly on the edge of the diamond cone. -/
theorem nothing_of_the_second_degree_vanishes_just_on_the_edge_of_the_diamond (a b c d e f : ℤ)
    (h : ∀ t x y : ℤ, AtMostHops t ((0 : ℤ), (0 : ℤ)) (x, y) →
      ¬ AtMostHops (t - 1) ((0 : ℤ), (0 : ℤ)) (x, y) →
      a * t ^ 2 + b * x ^ 2 + c * y ^ 2 + d * t * x + e * t * y + f * x * y = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have h1 := h 1 1 0 (by unfold AtMostHops; norm_num) (by unfold AtMostHops; norm_num)
  have h2 := h 1 (-1) 0 (by unfold AtMostHops; norm_num) (by unfold AtMostHops; norm_num)
  have h3 := h 1 0 1 (by unfold AtMostHops; norm_num) (by unfold AtMostHops; norm_num)
  have h4 := h 1 0 (-1) (by unfold AtMostHops; norm_num) (by unfold AtMostHops; norm_num)
  have h5 := h 2 1 1 (by unfold AtMostHops; norm_num) (by unfold AtMostHops; norm_num)
  have h6 := h 2 1 (-1) (by unfold AtMostHops; norm_num) (by unfold AtMostHops; norm_num)
  norm_num at h1 h2 h3 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The round disc with half the square of the hop rate lies inside the diamond. -/
theorem a_round_disc_of_half_the_square_fits_the_diamond (n x y : ℤ) (hn : 0 ≤ n)
    (h : 2 * (x ^ 2 + y ^ 2) ≤ n ^ 2) : AtMostHops n ((0 : ℤ), (0 : ℤ)) (x, y) := by
  unfold AtMostHops
  dsimp only
  have hp : (x + y) ^ 2 ≤ n ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have hm : (x - y) ^ 2 ≤ n ^ 2 := by nlinarith [sq_nonneg (x + y)]
  have key : ∀ z : ℤ, z ^ 2 ≤ n ^ 2 → z ≤ n := by
    intro z hz
    by_contra hcon
    have hlt : n < z := lt_of_not_ge hcon
    nlinarith
  have k1 := key (x + y) hp
  have k2 := key (x - y) hm
  have k3 := key (-(x + y)) (by nlinarith)
  have k4 := key (-(x - y)) (by nlinarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- No faster round disc lies inside the diamond. -/
theorem no_faster_round_disc_fits (num den : ℕ) (hnum : 0 < num)
    (hfit : ∀ m n : ℕ, den * (2 * m ^ 2) ≤ num * n ^ 2 → 2 * m ≤ n) : 2 * num ≤ den := by
  by_contra hcon
  obtain ⟨j, rfl⟩ : ∃ j, num = j + 1 := ⟨num - 1, by omega⟩
  have hden : den ≤ 2 * j + 1 := by omega
  have hid : (j + 1) * (4 * j + 3) ^ 2 = (2 * j + 1) * (2 * (2 * j + 2) ^ 2) + (j + 1) := by ring
  have hle : den * (2 * (2 * j + 2) ^ 2) ≤ (j + 1) * (4 * j + 3) ^ 2 := by
    have h1 : den * (2 * (2 * j + 2) ^ 2) ≤ (2 * j + 1) * (2 * (2 * j + 2) ^ 2) :=
      Nat.mul_le_mul_right _ hden
    omega
  have h := hfit (2 * j + 2) (4 * j + 3) hle
  omega

theorem the_hop_count_is_flat_across (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    hopCount (x + 1, y) = hopCount (x, y + 1) := by
  unfold hopCount
  dsimp only
  have h1 : (((x + 1).natAbs : ℕ) : ℤ) = x + 1 := Int.natAbs_of_nonneg (by linarith)
  have h2 : ((y.natAbs : ℕ) : ℤ) = y := Int.natAbs_of_nonneg hy
  have h3 : ((x.natAbs : ℕ) : ℤ) = x := Int.natAbs_of_nonneg hx
  have h4 : (((y + 1).natAbs : ℕ) : ℤ) = y + 1 := Int.natAbs_of_nonneg (by linarith)
  omega

theorem the_hop_count_has_no_second_difference_across (x y : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    hopCount (x + 1, y - 1) + hopCount (x - 1, y + 1) = 2 * hopCount (x, y) := by
  unfold hopCount
  dsimp only
  have h1 : (((x + 1).natAbs : ℕ) : ℤ) = x + 1 := Int.natAbs_of_nonneg (by linarith)
  have h2 : (((y - 1).natAbs : ℕ) : ℤ) = y - 1 := Int.natAbs_of_nonneg (by linarith)
  have h3 : (((x - 1).natAbs : ℕ) : ℤ) = x - 1 := Int.natAbs_of_nonneg (by linarith)
  have h4 : (((y + 1).natAbs : ℕ) : ℤ) = y + 1 := Int.natAbs_of_nonneg (by linarith)
  have h5 : ((x.natAbs : ℕ) : ℤ) = x := Int.natAbs_of_nonneg (by linarith)
  have h6 : ((y.natAbs : ℕ) : ℤ) = y := Int.natAbs_of_nonneg (by linarith)
  omega

end APFPaper6.Ways

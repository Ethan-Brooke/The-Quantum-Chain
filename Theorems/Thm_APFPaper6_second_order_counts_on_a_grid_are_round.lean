/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_second_order_counts_on_a_grid_are_round
title: On a square grid what is of the second order is round with no further arrangement: a quantity of the second degree kept by the quarter turn is a multiple of the squared distance, in space and with a time; and the spread of the ways of n steps, read along any direction, depends on the direction only through its square; the grid first shows at the fourth power
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 04111ddadfab699dc09bdff77fd7f940eb7bba12755081f93e8c14d23b396512), kept in Old/ as
 Thm_APFPaper6_second_order_counts_on_a_grid_are_round_pre-restating_v189_2026-11-21.lean. No declaration is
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
source: Def_APFPaper6_WaysOnAGrid. Thm_APFPaper6_no_whole_hop_count_is_round (pass 57), which this file
 qualifies: that result is about a count of hops, which is of the first degree. Paper 6 Supplement
 v2.26:955-962 (the metric as a second derivative of the cost in the velocity). Paper 0 v6.3.2:3487 (the
 parallelogram identity is asked of the squared germ). D'Ariano and Perinotti, Phys. Rev. A 90, 062106
 (arXiv 1306.1934), abstract as returned by a web search on 2026-11-19, the paper NOT read: a lattice
 automaton with discrete isotropy gives the Dirac equation for small wave-vector, with Lorentz covariance
 distorted at the far end.
consumes_inputs: none.
statement: (a_second_degree_count_kept_by_the_quarter_turn_is_round) if a x squared, b x y, c y squared
 reads the same after the quarter turn at every whole point, then b is nothing and a is c.
 (and_with_a_time_its_cone_is_round) the same with a time: the mixed terms are nothing and the two places
 carry one number. (the_ways_are_four_to_the_n, the_ways_have_no_drift) there are 4 to the n ways, and
 the total of any first-degree reading at their ends is 4 to the n times its value at the start.
 (the_spread_of_the_ways_is_round) twice the total of the squared reading p x + q y is 4 to the n times
 (twice its square at the start, and n times p squared and q squared).
 (the_spread_depends_only_on_the_square) so two directions with the same square have the same spread.
 (five_along_and_three_four_spread_alike) five-along and three-and-four spread alike at every n.
 (the_mean_square_distance_is_n) the total of the squared distance from the start is 4 to the n times n.
 (the_grid_shows_at_the_fourth_power) at one step the totals of the fourth powers of the two readings
 are 1250 and 674.
reading: pass 57 showed that a count of hops cannot be round. That is a statement about the edge of what
 can be reached. What a square grid does to quantities of the second degree is the opposite: its own four
 turns force them round. So a plain grid with nearest neighbours has a round second-order shape exactly,
 and corners only from the fourth order on. Plain counting of ways spreads as the square root of n: it
 gives a round shape and no speed. A cone needs ways that cancel, which is not built here.
not_claimed: that the cone of light is where the ways go; that ways carry signs or weights; a wave; a
 speed; anything about the other seat's ways.
-/
import Definitions.Def_APFPaper6_WaysOnAGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.Ways

/-- A quantity of the second degree kept by the quarter turn is a multiple of the squared distance. -/
theorem a_second_degree_count_kept_by_the_quarter_turn_is_round (a b c : ℤ)
    (h : ∀ x y : ℤ, a * (-y) ^ 2 + b * (-y) * x + c * x ^ 2 = a * x ^ 2 + b * x * y + c * y ^ 2) :
    b = 0 ∧ a = c := by
  have h1 := h 1 0
  have h2 := h 1 1
  norm_num at h1 h2
  constructor <;> linarith

/-- With a time: the mixed terms vanish and the two places carry one number, so the cone is round. -/
theorem and_with_a_time_its_cone_is_round (a b c d e f : ℤ)
    (h : ∀ t x y : ℤ,
      a * t ^ 2 + b * (-y) ^ 2 + c * x ^ 2 + d * t * (-y) + e * t * x + f * (-y) * x =
        a * t ^ 2 + b * x ^ 2 + c * y ^ 2 + d * t * x + e * t * y + f * x * y) :
    b = c ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have h1 := h 0 1 0
  have h2 := h 0 1 1
  have h3 := h 1 1 0
  have h4 := h 1 0 1
  norm_num at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem the_ways_are_four_to_the_n (n : ℕ) (a : ℤ × ℤ) :
    totalOverWays n (fun _ => 1) a = 4 ^ n := by
  induction n generalizing a with
  | zero => simp [totalOverWays]
  | succ k ih =>
    simp only [totalOverWays, ih]
    ring

theorem the_ways_have_no_drift (n : ℕ) (p q : ℤ) (a : ℤ × ℤ) :
    totalOverWays n (fun v => p * v.1 + q * v.2) a = 4 ^ n * (p * a.1 + q * a.2) := by
  induction n generalizing a with
  | zero => simp [totalOverWays]
  | succ k ih =>
    simp only [totalOverWays, ih]
    ring

/-- The spread of the ways, read along any direction, depends on it only through its square. -/
theorem the_spread_of_the_ways_is_round (n : ℕ) (p q : ℤ) (a : ℤ × ℤ) :
    2 * totalOverWays n (fun v => (p * v.1 + q * v.2) ^ 2) a =
      4 ^ n * (2 * (p * a.1 + q * a.2) ^ 2 + n * (p ^ 2 + q ^ 2)) := by
  induction n generalizing a with
  | zero =>
    simp [totalOverWays]
  | succ k ih =>
    have h1 := ih (a.1 + 1, a.2)
    have h2 := ih (a.1 - 1, a.2)
    have h3 := ih (a.1, a.2 + 1)
    have h4 := ih (a.1, a.2 - 1)
    dsimp only at h1 h2 h3 h4
    simp only [totalOverWays]
    push_cast
    have e : (4 : ℤ) ^ (k + 1) = 4 * 4 ^ k := by ring
    rw [e]
    linarith [h1, h2, h3, h4, (by ring : 4 * (4 : ℤ) ^ k *
      (2 * (p * a.1 + q * a.2) ^ 2 + ((k : ℤ) + 1) * (p ^ 2 + q ^ 2)) =
      4 ^ k * (2 * (p * (a.1 + 1) + q * a.2) ^ 2 + (k : ℤ) * (p ^ 2 + q ^ 2)) +
      4 ^ k * (2 * (p * (a.1 - 1) + q * a.2) ^ 2 + (k : ℤ) * (p ^ 2 + q ^ 2)) +
      4 ^ k * (2 * (p * a.1 + q * (a.2 + 1)) ^ 2 + (k : ℤ) * (p ^ 2 + q ^ 2)) +
      4 ^ k * (2 * (p * a.1 + q * (a.2 - 1)) ^ 2 + (k : ℤ) * (p ^ 2 + q ^ 2)))]

theorem the_spread_depends_only_on_the_square (n : ℕ) (p q r s : ℤ)
    (h : p ^ 2 + q ^ 2 = r ^ 2 + s ^ 2) :
    totalOverWays n (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) =
      totalOverWays n (fun v => (r * v.1 + s * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) := by
  have h1 := the_spread_of_the_ways_is_round n p q ((0 : ℤ), (0 : ℤ))
  have h2 := the_spread_of_the_ways_is_round n r s ((0 : ℤ), (0 : ℤ))
  rw [h] at h1
  simp only [mul_zero, add_zero] at h1 h2
  linarith

theorem five_along_and_three_four_spread_alike (n : ℕ) :
    totalOverWays n (fun v => (5 * v.1 + 0 * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) =
      totalOverWays n (fun v => (3 * v.1 + 4 * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) :=
  the_spread_depends_only_on_the_square n 5 0 3 4 (by norm_num)

/-- Plain counting of ways spreads as the square root of the number of steps. -/
theorem the_mean_square_distance_is_n (n : ℕ) (a : ℤ × ℤ) :
    totalOverWays n (fun v => v.1 ^ 2 + v.2 ^ 2) a = 4 ^ n * (a.1 ^ 2 + a.2 ^ 2 + n) := by
  induction n generalizing a with
  | zero => simp [totalOverWays]
  | succ k ih =>
    simp only [totalOverWays, ih]
    push_cast
    ring

theorem the_grid_shows_at_the_fourth_power :
    totalOverWays 1 (fun v => (5 * v.1 + 0 * v.2) ^ 4) ((0 : ℤ), (0 : ℤ)) = 1250 ∧
      totalOverWays 1 (fun v => (3 * v.1 + 4 * v.2) ^ 4) ((0 : ℤ), (0 : ℤ)) = 674 := by
  constructor <;> norm_num [totalOverWays]

end APFPaper6.Ways

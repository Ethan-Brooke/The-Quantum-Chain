/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_RoundCone
title: Data for asking what could give a round cone: the hop count of a square grid, the squared distance on whole and on rational points, the turn belonging to a pair of whole numbers, the three-four-five turn with its factor of five left in, a unit step between rational points, and whole spots ordered by "at least as late as far"
inputs_revision: 2026-11-20.2 (no declared input is consumed)
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 3e7dccc75a2825af92492fc4c2af797b4b93fb58f52a69daede3980297737fa5), kept in Old/ as
 Def_APFPaper6_RoundCone_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED BYTES
 ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON: it imports Mathlib only. Its code uses no declared form of an input and
 none of B03 or B05.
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
source: the author, 2026-11-19 05:54 HST: "Proceed", to this seat's "Next I would take the corner problem head
 on: what arrangement of contexts could give a round cone". Paper 0 v6.3.2:3476-3494, the metric-emergence
 ladder: stage 1 "discrete, finite"; stage 2 a germ that is "the refinement-limit of comparison cost per
 unit displacement" and "homogeneous"; stage 3 "no quadratic form is yet implied"; stage 4 "If --- and only
 if --- the squared germ satisfies the parallelogram identity". Thm_APFPaper6_hop_cone_on_a_grid_is_not_round
 (pass 56). The codebank's irrational gate (`apf/irrational_gate_holonomy.py`, read 2026-11-14 for pass 43;
 the other seat's note of 2026-11-19 reports it as two exchanges at the 3-4-5 angle; not re-read today).
standing: SUPPLIED. Bare data. It meets no declared form and is not derived from the eight.
statement: hopCount v is the number of steps along rows and columns to v. sqLen and sqLenQ are the squared
 distance of a whole and of a rational point. pairTurn p q is the turn of rational points whose numbers are
 p squared less q squared, twice p q, over p squared and q squared. turn345 is the turn for 2 and 1 with
 its factor of five left in. UnitStep a b says b is a, or at squared distance one from a. A Spot is a time
 and two places in whole numbers; one spot is before another when the second is not earlier and its
 squared distance in place is at most its squared distance in time.
-/
import Mathlib.Order.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.RoundCone

/-- The number of steps along rows and columns from the start to `v` on a square grid. -/
def hopCount (v : ℤ × ℤ) : ℕ := v.1.natAbs + v.2.natAbs

/-- The squared distance of a whole point from the start. -/
def sqLen (v : ℤ × ℤ) : ℤ := v.1 ^ 2 + v.2 ^ 2

/-- The squared distance of a rational point from the start. -/
def sqLenQ (v : ℚ × ℚ) : ℚ := v.1 ^ 2 + v.2 ^ 2

/-- The turn belonging to a pair of whole numbers. -/
def pairTurn (p q : ℤ) (v : ℚ × ℚ) : ℚ × ℚ :=
  ((((p : ℚ) ^ 2 - (q : ℚ) ^ 2) * v.1 - 2 * (p : ℚ) * (q : ℚ) * v.2) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2),
    (2 * (p : ℚ) * (q : ℚ) * v.1 + ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) * v.2) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2))

/-- The three-four-five turn with its factor of five left in. -/
def turn345 (v : ℤ × ℤ) : ℤ × ℤ := (3 * v.1 - 4 * v.2, 4 * v.1 + 3 * v.2)

/-- `b` is `a`, or at squared distance one from `a`. -/
def UnitStep (a b : ℚ × ℚ) : Prop := b = a ∨ (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 = 1

/-- A time and two places, in whole numbers. -/
@[ext] structure Spot where
  t : ℤ
  x : ℤ
  y : ℤ

/-- One spot is before another when the second is not earlier and is at least as late as it is far. -/
instance : PartialOrder Spot where
  le a b := 0 ≤ b.t - a.t ∧ (b.x - a.x) ^ 2 + (b.y - a.y) ^ 2 ≤ (b.t - a.t) ^ 2
  le_refl a := by
    constructor <;> simp
  le_trans a b c hab hbc := by
    obtain ⟨h1, h2⟩ := hab
    obtain ⟨h3, h4⟩ := hbc
    have key : ∀ T S X Y P Q : ℤ, 0 ≤ T → 0 ≤ S → X ^ 2 + Y ^ 2 ≤ T ^ 2 → P ^ 2 + Q ^ 2 ≤ S ^ 2 →
        (X + P) ^ 2 + (Y + Q) ^ 2 ≤ (T + S) ^ 2 := by
      intro T S X Y P Q hT hS hXY hPQ
      by_cases h : X * P + Y * Q ≤ T * S
      · nlinarith
      · have hlt : T * S < X * P + Y * Q := lt_of_not_ge h
        have hTS : 0 ≤ T * S := mul_nonneg hT hS
        have a1 : (T * S) ^ 2 < (X * P + Y * Q) ^ 2 := by nlinarith
        have a2 : (X * P + Y * Q) ^ 2 + (X * Q - Y * P) ^ 2 = (X ^ 2 + Y ^ 2) * (P ^ 2 + Q ^ 2) := by
          ring
        have a3 : (X ^ 2 + Y ^ 2) * (P ^ 2 + Q ^ 2) ≤ T ^ 2 * S ^ 2 :=
          mul_le_mul hXY hPQ (add_nonneg (sq_nonneg P) (sq_nonneg Q)) (sq_nonneg T)
        nlinarith [sq_nonneg (X * Q - Y * P)]
    have h := key (b.t - a.t) (c.t - b.t) (b.x - a.x) (b.y - a.y) (c.x - b.x) (c.y - b.y) h1 h3 h2 h4
    have e1 : c.t - a.t = (b.t - a.t) + (c.t - b.t) := by ring
    have e2 : c.x - a.x = (b.x - a.x) + (c.x - b.x) := by ring
    have e3 : c.y - a.y = (b.y - a.y) + (c.y - b.y) := by ring
    refine ⟨by linarith, ?_⟩
    rw [e1, e2, e3]
    exact h
  le_antisymm a b hab hba := by
    obtain ⟨h1, h2⟩ := hab
    obtain ⟨h3, _⟩ := hba
    have ht : b.t - a.t = 0 := by linarith
    rw [ht] at h2
    have hx : (b.x - a.x) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (b.y - a.y)]) (sq_nonneg _)
    have hy : (b.y - a.y) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (b.x - a.x)]) (sq_nonneg _)
    have hx' : b.x - a.x = 0 := by simpa using hx
    have hy' : b.y - a.y = 0 := by simpa using hy
    ext <;> linarith

end APFPaper6.RoundCone

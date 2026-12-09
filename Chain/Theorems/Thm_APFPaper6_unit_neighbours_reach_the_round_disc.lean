/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_unit_neighbours_reach_the_round_disc
title: If a context's neighbours are the rational points one unit away, in whatever direction, then what is reached in n records lies in the round disc of n units, and the edge of the disc is reached along the row, along three-and-four, and along the direction of every pair of whole numbers
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 437e7761c4d95fd3a424da165c83da0d634e7d561c12d43515f5ca498f4f40dd), kept in Old/ as
 Thm_APFPaper6_unit_neighbours_reach_the_round_disc_pre-restating_v189_2026-11-21.lean. No declaration is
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
source: Def_APFPaper6_RoundCone (UnitStep); Def_APFPaper6_JointRecordOrder (ChainOf);
 Thm_APFPaper6_the_square_is_round_in_the_family. Bombelli, Henson and Sorkin, "Discreteness without
 symmetry breaking: a theorem" (arXiv gr-qc/0605006), abstract and conclusion as returned by a web search
 on 2026-11-19, the paper NOT read: no finite-valency graph can be tied to a sprinkling in keeping with
 Lorentz invariance.
consumes_inputs: none. SUPPLIED: contexts at rational points; a record hands on to any point one unit
 away.
statement: (one_more_unit_step) a point no more than N from the start, moved one unit, is no more than
 N + 1 from it. (unit_steps_stay_in_the_round_disc) n unit steps end at squared distance at most n
 squared. (reaches_along_a_unit_step) n steps along one unit direction reach n times it.
 (the_row_in_five, the_slant_in_five) both (5, 0) and (3, 4) are reached in five.
 (the_edge_is_reached_along_every_whole_pair) for whole numbers p and q, not both nothing, the point
 (p squared less q squared, twice p q) is reached in p squared and q squared records, and that is its
 distance. (a_unit_neighbour_for_every_whole_pair) a context has a neighbour one unit away in the
 direction of every such pair.
reading: this is one arrangement in which the cone is round, in the sense that the reach is inside the
 round disc and touches its edge in every direction a pair of whole numbers gives. Its price is that a
 context has neighbours without bound, and that they sit on ever finer grids. That agrees with the
 theorem cited above. It is a supplied arrangement, not a derived one.
not_claimed: that every point of the disc is reached, or reached to any closeness (not typed); that the
 neighbours of a context are the points one unit away; an order of records for this arrangement.
-/
import Definitions.Def_APFPaper6_RoundCone
import Definitions.Def_APFPaper6_JointRecordOrder
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.RoundCone

open APFPaper6.JointRecords

theorem one_more_unit_step (X Y s t N : ℚ) (hN : 0 ≤ N) (h : X ^ 2 + Y ^ 2 ≤ N ^ 2)
    (hu : s ^ 2 + t ^ 2 = 1) : (X + s) ^ 2 + (Y + t) ^ 2 ≤ (N + 1) ^ 2 := by
  have hc : X * s + Y * t ≤ N := by
    by_contra hcon
    have hlt : N < X * s + Y * t := lt_of_not_ge hcon
    have a1 : N ^ 2 < (X * s + Y * t) ^ 2 := by nlinarith
    have a2 : (X * s + Y * t) ^ 2 + (X * t - Y * s) ^ 2 = (X ^ 2 + Y ^ 2) * (s ^ 2 + t ^ 2) := by
      ring
    rw [hu, mul_one] at a2
    nlinarith [sq_nonneg (X * t - Y * s)]
  nlinarith

/-- What is reached in `n` records lies in the round disc of `n` units. -/
theorem unit_steps_stay_in_the_round_disc (n : ℕ) (a b : ℚ × ℚ) (h : ChainOf UnitStep n a b) :
    (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 ≤ (n : ℚ) ^ 2 := by
  induction h with
  | refl a => simp
  | @tail k e f g _ hstep ih =>
    have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    unfold UnitStep at hstep
    push_cast
    rcases hstep with hgf | hu
    · rw [hgf]
      nlinarith
    · have h1 := one_more_unit_step (f.1 - e.1) (f.2 - e.2) (g.1 - f.1) (g.2 - f.2) k hk ih hu
      have e1 : g.1 - e.1 = (f.1 - e.1) + (g.1 - f.1) := by ring
      have e2 : g.2 - e.2 = (f.2 - e.2) + (g.2 - f.2) := by ring
      rw [e1, e2]
      exact h1

theorem reaches_along_a_unit_step (u : ℚ × ℚ) (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (a : ℚ × ℚ) (n : ℕ) :
    ChainOf UnitStep n a (a.1 + (n : ℚ) * u.1, a.2 + (n : ℚ) * u.2) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact ChainOf.refl a
  | succ k ih =>
    refine ChainOf.tail ih (Or.inr ?_)
    dsimp only
    push_cast
    have e1 : a.1 + ((k : ℚ) + 1) * u.1 - (a.1 + (k : ℚ) * u.1) = u.1 := by ring
    have e2 : a.2 + ((k : ℚ) + 1) * u.2 - (a.2 + (k : ℚ) * u.2) = u.2 := by ring
    rw [e1, e2]
    exact hu

theorem the_row_in_five :
    ChainOf UnitStep 5 (((0 : ℚ), (0 : ℚ)) : ℚ × ℚ) ((5 : ℚ), (0 : ℚ)) := by
  have h := reaches_along_a_unit_step ((1 : ℚ), (0 : ℚ)) (by norm_num) ((0 : ℚ), (0 : ℚ)) 5
  norm_num at h
  exact h

theorem the_slant_in_five :
    ChainOf UnitStep 5 (((0 : ℚ), (0 : ℚ)) : ℚ × ℚ) ((3 : ℚ), (4 : ℚ)) := by
  have h := reaches_along_a_unit_step ((3 : ℚ) / 5, (4 : ℚ) / 5) (by norm_num) ((0 : ℚ), (0 : ℚ)) 5
  norm_num at h
  exact h

/-- A context has a neighbour one unit away in the direction of every pair of whole numbers. -/
theorem a_unit_neighbour_for_every_whole_pair (p q : ℕ) (hpq : 0 < p ^ 2 + q ^ 2) :
    UnitStep ((0 : ℚ), (0 : ℚ))
      ((((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2)),
        (2 * (p : ℚ) * (q : ℚ)) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2)) := by
  have hc : ((p : ℚ) ^ 2 + (q : ℚ) ^ 2) ≠ 0 := by
    have : (0 : ℚ) < (p : ℚ) ^ 2 + (q : ℚ) ^ 2 := by exact_mod_cast hpq
    exact ne_of_gt this
  right
  dsimp only
  field_simp
  ring

/-- The edge of the round disc is reached along the direction of every pair of whole numbers. -/
theorem the_edge_is_reached_along_every_whole_pair (p q : ℕ) (hpq : 0 < p ^ 2 + q ^ 2) :
    ChainOf UnitStep (p ^ 2 + q ^ 2) (((0 : ℚ), (0 : ℚ)) : ℚ × ℚ)
        ((p : ℚ) ^ 2 - (q : ℚ) ^ 2, 2 * (p : ℚ) * (q : ℚ)) ∧
      ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) ^ 2 + (2 * (p : ℚ) * (q : ℚ)) ^ 2 =
        (((p ^ 2 + q ^ 2 : ℕ) : ℚ)) ^ 2 := by
  have hc : ((p : ℚ) ^ 2 + (q : ℚ) ^ 2) ≠ 0 := by
    have : (0 : ℚ) < (p : ℚ) ^ 2 + (q : ℚ) ^ 2 := by exact_mod_cast hpq
    exact ne_of_gt this
  constructor
  · have hu : ((((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2))) ^ 2 +
        ((2 * (p : ℚ) * (q : ℚ)) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2)) ^ 2 = 1 := by
      field_simp
      ring
    have h := reaches_along_a_unit_step
      ((((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2)),
        (2 * (p : ℚ) * (q : ℚ)) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2)) hu ((0 : ℚ), (0 : ℚ)) (p ^ 2 + q ^ 2)
    have e1 : (0 : ℚ) + ((p ^ 2 + q ^ 2 : ℕ) : ℚ) *
        (((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2)) = (p : ℚ) ^ 2 - (q : ℚ) ^ 2 := by
      push_cast
      field_simp
      ring
    have e2 : (0 : ℚ) + ((p ^ 2 + q ^ 2 : ℕ) : ℚ) *
        ((2 * (p : ℚ) * (q : ℚ)) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2)) = 2 * (p : ℚ) * (q : ℚ) := by
      push_cast
      field_simp
      ring
    dsimp only at h
    rw [e1, e2] at h
    exact h
  · push_cast
    ring

end APFPaper6.RoundCone

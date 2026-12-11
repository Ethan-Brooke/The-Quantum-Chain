/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_hop_cone_on_a_grid_is_not_round
title: On a grid of contexts where a joint record hands on only to a neighbouring context, a context k hops away is not reached in fewer than k records, and what is reached in a given number of records is a diamond and not a round disc: five along a row and three-and-four on the slant are equally far as the crow flies, and the first is reached in five records while the second is not reached in six
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 80a4410f8950935787633d6d3d3cf13d8c663da4e02b0e47ea89ef983aba0c1f), kept in Old/ as
 Thm_APFPaper6_hop_cone_on_a_grid_is_not_round_pre-restating_v189_2026-11-21.lean. No declaration is changed.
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
source: Def_APFPaper6_JointRecordOrder (AtMostHops, HandsOn, gridTurn, ChainOf). Paper 6 Supplement
 v2.26:994-1008 (Step 2: interface operations can be applied symmetrically in space) and 1080 (the
 independent interfaces are the spatial points; the lattice of loci). Paper 6 v3.20, the manifold section
 (the derived geometric structure of the lattice of loci). Paper 0 v6.3.2:3494 (the signature and dimension
 gates close in Paper 6 "in the represented smooth regime under H1--H3").
 Thm_APFPaper6_boosts_live_in_the_family (pass 55: the stretches are symmetries of the family of finer
 contexts and of no one context).
consumes_inputs: none. SUPPLIED: the contexts stand on a square grid and hand on to neighbours.
statement: (far_takes_records_on_a_grid) n handings-on reach only contexts at most n hops away.
 (reaches_along_a_row, five_along_a_row) a context n along a row is reached in n. (the_slant_is_seven_hops,
 the_slant_is_not_reached_in_six) the context three along and four up is at most seven hops away and not at most six,
 and no six handings-on reach it. (equally_far_as_the_crow_flies) five squared is three squared and four
 squared. (the_hop_cone_is_not_round) all of that in one statement. (a_quarter_turn_keeps_hops) the quarter
 turn of the grid keeps hop counts. (no_hop_keeping_map_takes_the_row_to_the_slant) no map of the grid
 that keeps hop counts and keeps the starting context takes the one to the other.
reading: with more than one direction of space, counting handings-on gives a cone with corners. One grid of
 contexts has the quarter turns and no other turn, as one context had the single steps and no stretch
 (pass 55). A round cone, like a boost, would have to come from the family of finer contexts or from
 something not yet said. This is a limit on the result of Thm_APFPaper6_far_takes_records, not a
 refutation of the papers: Paper 0 places Paper 6's closure of the cone in the represented smooth regime.
not_claimed: that contexts stand on a square grid; an order of records on a grid (not built); that the
 family of finer grids restores the round cone (not built); three dimensions.
-/
import Definitions.Def_APFPaper6_JointRecordOrder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.JointRecords

/-- A context `k` hops away is not reached in fewer than `k` records. -/
theorem far_takes_records_on_a_grid (n : ℕ) (a b : ℤ × ℤ) (h : ChainOf HandsOn n a b) :
    AtMostHops (n : ℤ) a b := by
  induction h with
  | refl a =>
    unfold AtMostHops
    simp
  | tail _ hstep ih =>
    unfold HandsOn at hstep
    unfold AtMostHops at *
    push_cast
    omega

theorem reaches_along_a_row (a : ℤ × ℤ) (n : ℕ) :
    ChainOf HandsOn n a (a.1 + (n : ℤ), a.2) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    exact ChainOf.refl a
  | succ k ih =>
    refine ChainOf.tail ih ?_
    unfold HandsOn AtMostHops
    dsimp only
    push_cast
    omega

theorem five_along_a_row : ChainOf HandsOn 5 (((0 : ℤ), (0 : ℤ)) : ℤ × ℤ) ((5 : ℤ), (0 : ℤ)) := by
  have h := reaches_along_a_row (((0 : ℤ), (0 : ℤ)) : ℤ × ℤ) 5
  simpa using h

theorem the_slant_is_seven_hops :
    AtMostHops 7 (((0 : ℤ), (0 : ℤ)) : ℤ × ℤ) ((3 : ℤ), (4 : ℤ)) ∧
      ¬ AtMostHops 6 (((0 : ℤ), (0 : ℤ)) : ℤ × ℤ) ((3 : ℤ), (4 : ℤ)) := by
  unfold AtMostHops
  constructor <;> norm_num

theorem the_slant_is_not_reached_in_six :
    ¬ ChainOf HandsOn 6 (((0 : ℤ), (0 : ℤ)) : ℤ × ℤ) ((3 : ℤ), (4 : ℤ)) := by
  intro h
  have h6 := far_takes_records_on_a_grid 6 _ _ h
  exact the_slant_is_seven_hops.2 (by simpa using h6)

theorem equally_far_as_the_crow_flies : (5 : ℤ) ^ 2 + 0 ^ 2 = 3 ^ 2 + 4 ^ 2 := by
  norm_num

/-- What is reached in a given number of records is not a round disc. -/
theorem the_hop_cone_is_not_round :
    ∃ a b : ℤ × ℤ, a.1 ^ 2 + a.2 ^ 2 = b.1 ^ 2 + b.2 ^ 2 ∧
      ChainOf HandsOn 5 (((0 : ℤ), (0 : ℤ)) : ℤ × ℤ) a ∧
      ¬ ChainOf HandsOn 6 (((0 : ℤ), (0 : ℤ)) : ℤ × ℤ) b :=
  ⟨((5 : ℤ), (0 : ℤ)), ((3 : ℤ), (4 : ℤ)), by norm_num, five_along_a_row,
    the_slant_is_not_reached_in_six⟩

theorem a_quarter_turn_keeps_hops (n : ℤ) (a b : ℤ × ℤ) :
    AtMostHops n (gridTurn a) (gridTurn b) ↔ AtMostHops n a b := by
  unfold AtMostHops gridTurn
  dsimp only
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem no_hop_keeping_map_takes_the_row_to_the_slant :
    ¬ ∃ g : ℤ × ℤ → ℤ × ℤ,
      (∀ (n : ℤ) (a b : ℤ × ℤ), AtMostHops n (g a) (g b) ↔ AtMostHops n a b) ∧
        g ((0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ)) ∧ g ((5 : ℤ), (0 : ℤ)) = ((3 : ℤ), (4 : ℤ)) := by
  rintro ⟨g, hg, h0, h5⟩
  have h := (hg 6 ((0 : ℤ), (0 : ℤ)) ((5 : ℤ), (0 : ℤ))).mpr (by unfold AtMostHops; norm_num)
  rw [h0, h5] at h
  exact the_slant_is_seven_hops.2 h

end APFPaper6.JointRecords

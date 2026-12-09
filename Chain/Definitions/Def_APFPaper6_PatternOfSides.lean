/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_PatternOfSides
title: The pattern of sides of a joined pair, what the turn in place does to a pattern, and the joined pairs of one weight
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 b947c4fac77773885ce6d2ba3e6ff8f4cbc8df3aeab2d9a03a10de1836e844bc), kept in Old/ as
 Def_APFPaper6_PatternOfSides_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED
 BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 6 modules of the two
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
source: Def_APFPaper6_SidesOfAJoinedPair (pass 83). The author's picture of 2026-11-19 22:15 HST (a weave
 whose crossings are over or under) and his "good,proceed" of 22:20 HST. The rulings of 2026-11-14 and
 2026-11-18 on file, read in the other seat's records.
status: SUPPLIED. That the pattern of sides is what is read at a place, and that a context is a place at
 one weight, are this seat's readings, put in to test the readings on file against the grid world.
statement: patternOf gives the eight sides of a joined pair with no part nought. turnPattern is what the
 turn in place does to a pattern: each side reads the side it trades with, turned over or not.
 readPattern reads one side off a pattern. pairWeight is the weight of a joined pair. pairsOfWeight n is
 the joined pairs of weight n. gridPair lists eight whole numbers, each a count less n, as a joined pair.
-/
import Definitions.Def_APFPaper6_SidesOfAJoinedPair

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- The pattern of sides of a joined pair with no part nought. -/
def patternOf (ψ : SidedPair) : Fin 8 → Bool := fun i => sideOfPart i ψ

/-- What the turn in place does to a pattern of sides. -/
def turnPattern (v : Fin 8 → Bool) : Fin 8 → Bool := fun i => xor (turnFlip i) (v (turnPerm i))

/-- Reading one side off a pattern. -/
def readPattern (i : Fin 8) (v : Fin 8 → Bool) : Bool := v i

/-- The weight of a joined pair. -/
def pairWeight (ψ : Num4 × Num4) : ℤ := weight ψ.1 + weight ψ.2

/-- The joined pairs of one weight. -/
def pairsOfWeight (n : ℤ) : Set (Num4 × Num4) := {ψ | pairWeight ψ = n}

/-- Eight counts below m, each read as a whole number less n, as a joined pair. -/
def gridPair (n : ℤ) (m : ℕ) (c : Fin 8 → Fin m) : Num4 × Num4 :=
  ((⟨(c 0 : ℕ) - n, (c 1 : ℕ) - n, (c 2 : ℕ) - n, (c 3 : ℕ) - n⟩ : Num4),
    (⟨(c 4 : ℕ) - n, (c 5 : ℕ) - n, (c 6 : ℕ) - n, (c 7 : ℕ) - n⟩ : Num4))

end APFPaper6.TurnRule3

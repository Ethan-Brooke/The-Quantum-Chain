/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_SidesOfAJoinedPair
title: The eight parts of a joined pair, the side each part is on, the turn in place with no cycle, and the table whose form is the weight
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 bb1cb8882c411bc6dd775f179b6255a8f723944baaa4bd84b15c2040ec40a8fe), kept in Old/ as
 Def_APFPaper6_SidesOfAJoinedPair_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED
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
source: Def_APFPaper6_JoinedHands (pass 77). The pull-back seat's Def_APFPaper5_K2_Hold and
 Def_APFPaper5_K2_HoldScore (its bundle v53, read first; carried into this tree with their bytes unchanged).
 The author's "Proceed." of 2026-11-19 19:32 HST, on row B of the world ledger.
status: SUPPLIED. The reading "the side of a distinction is the sign of a part of the number held" is this
 seat's, put in to test whether the turn in place is a hold as the spine path's K2 defines one. Nothing
 here is derived from a declared input or from a ruling. A part that is nought is on neither side, so the
 states here are the joined pairs with no part nought. The table of the weight is this seat's choice of a
 table; K1's table of the grid world is not built (row C of the world ledger).
statement: pairPart i gives the i-th of the eight parts of a joined pair: four of the wave's number, then
 four of the partner's. pairTurnInPlace is joinPair with c = 0, s = 1 and no cycle: the full quarter turn in
 place. partTurn is joinPair with c = 1, s = 1 and no cycle: a turn half way to it, not rescaled.
 EveryPartOnASide says no part is nought. SidedPair is the joined pairs with every part on a side.
 sideOfPart i reads whether the i-th part is above nought. turnSided is the turn in place on such pairs.
 turnPerm sends the i-th part to the (7 - i)-th. turnFlip marks the parts the turn turns over.
 weightTable has 1 where the two parts are the same and 0 elsewhere. partsReal reads the eight parts as
 real numbers.
-/
import Definitions.Def_APFPaper6_JoinedHands
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- The eight parts of a joined pair: four of the wave's number, then four of its partner's. -/
def pairPart (i : Fin 8) (ψ : Num4 × Num4) : ℤ :=
  ![ψ.1.r, ψ.1.x, ψ.1.y, ψ.1.z, ψ.2.r, ψ.2.x, ψ.2.y, ψ.2.z] i

/-- The full quarter turn in place, with no cycle. -/
def pairTurnInPlace (ψ : Num4 × Num4) : Num4 × Num4 :=
  joinPair 0 1 ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ψ

/-- A turn half way to the quarter turn, with no cycle. Not rescaled. -/
def partTurn (ψ : Num4 × Num4) : Num4 × Num4 :=
  joinPair 1 1 ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ψ

/-- Every part is on one side or the other: none is nought. -/
def EveryPartOnASide (ψ : Num4 × Num4) : Prop :=
  ψ.1.r ≠ 0 ∧ ψ.1.x ≠ 0 ∧ ψ.1.y ≠ 0 ∧ ψ.1.z ≠ 0 ∧ ψ.2.r ≠ 0 ∧ ψ.2.x ≠ 0 ∧ ψ.2.y ≠ 0 ∧ ψ.2.z ≠ 0

/-- The joined pairs with every part on a side. -/
def SidedPair : Type := {ψ : Num4 × Num4 // EveryPartOnASide ψ}

/-- The side a part is on: whether it is above nought. -/
def sideOfPart (i : Fin 8) (ψ : SidedPair) : Bool := decide (0 < pairPart i ψ.1)

/-- The turn in place, on the joined pairs with every part on a side. -/
def turnSided (ψ : SidedPair) : SidedPair :=
  ⟨pairTurnInPlace ψ.1, by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := ψ.2
    simp only [EveryPartOnASide, pairTurnInPlace, joinPair, qmul, nadd, nscale]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega⟩

/-- The rearrangement of the eight parts under the turn in place: the i-th reads the (7 - i)-th. -/
def turnPerm : Equiv.Perm (Fin 8) :=
  ⟨![7, 6, 5, 4, 3, 2, 1, 0], ![7, 6, 5, 4, 3, 2, 1, 0], by intro i; revert i; decide,
    by intro i; revert i; decide⟩

/-- The parts the turn in place turns over. -/
def turnFlip : Fin 8 → Bool := ![true, true, false, false, true, true, false, false]

/-- The table whose form is the weight: each part scores 1 with itself and 0 with every other. -/
def weightTable : Fin 8 → Fin 8 → ℝ := fun i j => if i = j then 1 else 0

/-- The eight parts of a joined pair, as real numbers. -/
def partsReal (ψ : Num4 × Num4) : Fin 8 → ℝ := fun i => ((pairPart i ψ : ℤ) : ℝ)

end APFPaper6.TurnRule3

/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_TheTurnAsAWord
title: The turn in place as a word of one fragment that keeps no record, in one context, with the eight sides listed
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 97c436fb7e6353462d74886fc71a2872e653eea29ec9a769a0afa041db4ae40d), kept in Old/ as
 Def_APFPaper6_TheTurnAsAWord_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 17 modules of the two
 seats and the repository. None of them is a declared-input module (a module named
 Def_APF_B.._DeclaredInput..), so its code uses no declared form of an input and none of B03 or B05. 1 of the
 17 is a file of the two seats named for an input (Def_APFB.. or Thm_APFB..): drafts that type a sentence, a
 reading or a supplied world. This entry does not say that any of them is the form of an input.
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
source: Def_APFPaper6_PatternOfSides, Def_APFPaper6_PartsWithoutSides. The pull-back seat's
 Def_APFPaper5_K2_RecordedSideStill, Def_APFPaper5_K2_RecordedClass and Def_APFPaper1_KeptByFragments
 (its bundle v53, read first; carried into this tree with their bytes unchanged). The author's
 "good,proceed" of 2026-11-19 22:20 HST.
status: SUPPLIED. A test set-up of this seat's: one context, one fragment that runs as the turn in place
 and keeps no record, the eight sides read as the listed distinctions. It is built to be checked against
 the pull-back seat's typed form of B06's twelfth sentence. It is not offered as the grid world's
 reading: the theorem file shows it breaks that sentence.
statement: turnStep says the one fragment runs from a pair to its turn in place. turnKeepsNoRecord says
 the fragment keeps no record. sidesRead reads the eight sides at the one context. allSidesListed lists
 all eight. oneTurnWord is the word of one fragment. recordedOfAPair is what is recorded of a pair, in
 the spine path's sense, for the book of own records.
-/
import Definitions.Def_APFPaper6_PatternOfSides
import Definitions.Def_APFPaper6_PartsWithoutSides
import Definitions.Def_APFPaper5_K1_PartyScore
import Definitions.Def_APFPaper5_K2_RecordedSideStill

set_option autoImplicit false
open APFPaper1.Continuation

namespace APFPaper6.TurnRule3

/-- The one fragment runs from a pair to its turn in place. -/
def turnStep : (g h : Unit) → Unit → SidedPair → SidedPair → Prop :=
  fun _ _ _ x y => y = turnSided x

/-- The fragment keeps no record. -/
def turnKeepsNoRecord : (g h k : Unit) → Unit → Finset (Fin 8) := fun _ _ _ _ => ∅

/-- The eight sides, read at the one context. -/
def sidesRead : (g : Unit) → Fin 8 → SidedPair → Bool := fun _ => sideOfPart

/-- All eight sides are listed. -/
def allSidesListed : (g : Unit) → Finset (Fin 8) := fun _ => Finset.univ

/-- The word of one fragment. -/
def oneTurnWord : Word (fun _ _ : Unit => Unit) () () := Word.cons () (Word.nil ())

/-- What is recorded of a pair, in the spine path's sense, for the book of own records: the records its
held family keeps. -/
def recordedOfAPair (ψ : SidedPair) : Fin 8 → ℝ :=
  APFPaper5.K2.recordedClass (APFPaper5.K1.keepsB ownRecordMark noJointRecord) sideOfPart Finset.univ ψ

end APFPaper6.TurnRule3

/-
RESTATED 2026-11-22 by the seat that wrote this file, on the author's "Yes" of 10:36 HST
(RULING_restate_K1_on_the_own_record_clause_with_markClass_in_its_own_file_and_build_bundle_v59_2026-11-22).
Only this block is new. The header below it is unchanged and is left as written. The code is unchanged except as
this block says. Where the header below differs from this block, this block governs. The file as it was:
Old/Thm_APFPaper5_K1_identity_exchange_pre-restating_v59_2026-11-22.lean, sha256
f9347ca15ac30920a90e53daf3d5d76e9a1af0e7c7358f7350b8909b8bc620c9 (the file of bundle v58).
 - MOVED OUT, unchanged: markClass, to Definitions/Def_APFPaper5_K1_MarkClass; and tableForm_markClass,
   table_linearizes, nondegenerate_of_faithful_identity, orientationForm_zero_of_symm, ledgerForm_eq_of_symm and
   sourcePartyScore_symm, to Theorems/Thm_APFPaper5_K1_own_record_family_identity_exchange, which this file now
   imports. What the header below says of them now describes those files.
 - KEPT, unchanged, character for character: source_counted_family_meets_all_of_K1_with_identity_exchange,
   statement and proof. It compiles to the same statement as in bundle v58, compared by script
   (Notes/signatures_of_the_declarations_of_the_three_files_in_v58.txt and
   Notes/signatures_of_the_declarations_of_the_eight_files_in_v59.txt). It is the K1 node of the hand-off of
   2026-11-16.
 - NEW, in the file this one imports: source_own_record_family_meets_all_of_K1_with_identity_exchange, the same
   conclusion from the own-record clause alone. The theorem kept here follows from it, since "counted" ends in
   that clause.
 - IMPORT LINES: Thm_APFPaper5_K1_own_record_family_identity_exchange now stands where
   Thm_APFPaper5_K1_record_book_table stood; Thm_APFPaper5_K1_source_counted_family is imported as before. A
   file that imports this one finds every declaration it found before.
 - THIS FILE RESTS ON Def_APFPaper1_FamilyCost, through "counted". By the ledger repository's records that node
   is uploaded and is not LIVE (BATCH_1_MANIFEST.json and RESUME.md, read on the build machine on 2026-11-22).
   By the author's word of 2026-11-22 09:27 HST, to the builder seat, "k1 may NOT rest on a node that isnt
   live": that seat's record,
   RULING_K1_may_not_rest_on_a_node_that_is_not_LIVE_the_K1_definition_stands_alone_and_the_author_signs_2026-11-22.
   So this file WAITS until that node is LIVE.
 - The block of 2026-11-16 below says "What this file now imports, all the way down: 10 modules". It is now 14
   files of the ledger tree. The family-cost node is among them, as it was among the 10. No declared input, as
   before (Notes/modules_under_the_two_K1_theorems_in_v59_as_Lean_lists_them.txt).
 - Still a DRAFT at this hash: not gated, not reviewed, not released, not built in the ledger repo, not built on
   the build machine. This file is one of the seven of the K1 cut released for the spine path on 2026-11-16 at
   15:09 HST (RULING_calls_5_to_12_as_advised_2026-11-16). That release was of the bytes it had then. The bytes
   as restated here are not released.
 - Unchanged: no lane; no claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
   Born is derived.
---- header as it stood in bundle v58 follows ----
CUT 2026-11-16 by the seat that wrote this file, on the author's "Yes" of 11:20 HST
(RULING_make_the_cut_for_K1_on_the_spine_2026-11-16). Only this block is new. The original header below
it is unchanged. The code is unchanged except as this block says. Where the original header differs from
this block, this block governs. Pre-cut copy: Old/Thm_APFPaper5_K1_identity_exchange_pre-cut_2026-11-16.lean, sha256
5c26600eda7b721f5defddee45946b97673ab369046eb093a904b83070e50125 (the file of bundles v39 to v44).
 - IMPORT LINES ONLY. Thm_APFPaper5_K1_on_source_data is replaced by
   Thm_APFPaper5_K1_source_counted_family, which holds the four theorems this file uses from it.
   Thm_APFPaper5_K1_bilinearization is dropped: nothing here uses it.
 - Every declaration here is unchanged, character for character.
 - What this file now imports, all the way down: 10 modules. Five definition files and five theorem
   files. No record ledger, no availability sentence, no least bill, no supplied pair, no declared input.
 - THE AUTHOR, 10:59 HST: "Yes" to K1 on the spine with its score and "counted" as definition nodes
   (RULING_K1_goes_on_the_spine_with_its_score_and_counted_as_definition_nodes_2026-11-16). This file
   holds the K1 node.
 - Still a DRAFT at this hash: not gated, not reviewed, not released, not built in the ledger repo, not
   built on the build machine.
 - Unchanged: no lane; no claim that the transfer is forced, that the carrier gap is closed or narrowed, or
   that Born is derived.
---- original header (2026-11-15) follows ----
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-15; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFPaper5_K1_identity_exchange
title: A recorded distinction is the same thing held and read, so every typed hypothesis of K1 holds for the ruled score of a counted family, with the identity as exchange and a zero orientation part
inputs_revision: 2026-11-20.2
restated: 2026-11-21 09:49 HST, for bundle v57, at the author's word of 09:43 HST, "yes", to this seat's question
 "Shall I build v57 as set out, yes or no?"
 (RULING_build_v57_with_the_headers_restated_to_2026-11-20.2_and_stage_the_run_2026-11-21; set out in
 TEE_UP_the_build_run_before_the_upload_bundle_v57_with_headers_restated_to_the_revision_in_force_2026-11-21).
 HEADER ONLY. Every line after this comment is the file as in bundle v56 (sha256
 13194b198d7b78d612b3a63f55b0fa434cb5444d5b518f652831b097ff76151a), kept in Old/ as
 Thm_APFPaper5_K1_identity_exchange_pre-restating_v57_2026-11-21.lean. No declaration is changed. THE
 RESTATED BYTES ARE NOT RELEASED.
 Changed in this header: the revision named on the inputs_revision line, which was 2026-11-14.1, and this
 entry. Nothing else.
 WHAT HAPPENED: since revision 2026-11-14.1, which this header named until now, five revisions of
 FOUNDATION_INPUTS were installed. Revision 2026-11-17.2, installed 2026-11-17 at 06:12 HST (sha256
 21e889b3b56b78cc571392fb652da60d22d81cbc79c7185ea6fed0f866fca65a;
 INSTALL_RECEIPT_FOUNDATION_INPUTS_2026-11-17): seven sentences were added to the end of B06's wording: the
 six quoted below as replaced at revision 2026-11-20.2, then "A process that keeps no record costs nothing."
 A reading of B02's first sentence and a guard on the declared Lean form of B07b were recorded. There is no
 installed revision 2026-11-16.1. Revision 2026-11-17.4, installed 2026-11-17 at 19:11 HST (sha256
 641cb7725112dc24168d4b5342e8ab94feb8f7cb8803ded1fbb8ac1daf6316c8;
 INSTALL_RECEIPT_FOUNDATION_INPUTS_2026-11-17.4_2026-11-17): two sentences were added to the end of B06: "A
 process that keeps no record changes nothing that is recorded. Every record a protocol keeps is the record
 of some tested distinction or family of tested distinctions, and is used for it." There is no installed
 revision 2026-11-17.3. Revision 2026-11-18.2, installed 2026-11-18 at 18:22 HST (sha256
 290a59cad5591706d9b929fc98dde9f1b1215b4e40dc3d8eff790e8c59090cf0;
 INSTALL_RECEIPT_FOUNDATION_INPUTS_2026-11-18.2_2026-11-18): the reading of B02's first sentence
 (reading_20261114_list_complete) is scoped to what is recorded. It now reads: "The distinctions of a
 context are complete for what is recorded: potential states that every distinction of the context reads
 alike are recorded alike. They may differ in what they hold unrecorded. Then what can follow them tells
 them apart, and no side does." It is a reading and not a commitment; B02's two sentences are unchanged.
 Revision 2026-11-18.3, installed 2026-11-18 at 19:50 HST (sha256
 95815d3a9ef01dd631bd52729a66a79531ff4590ed44d451be5882af20cc35b2;
 INSTALL_RECEIPT_FOUNDATION_INPUTS_2026-11-18.3_and_GATE_POLICY_2026-11-18.inputs.2_2026-11-18): one block
 was added that records where 13 cited files now resolve. No wording of a commitment changed. Revision
 2026-11-20.2, installed 2026-11-20 at 12:36 HST (sha256
 05c831bf6e786f168d9a9f0bb366b496388bd049960e9df3ca0acad8680d6252;
 INSTALL_RECEIPT_FOUNDATION_INPUTS_2026-11-20.2_2026-11-20): B06 is reduced. After its first four sentences,
 which are unchanged, it now reads: "To draw a distinction is to keep its record: each distinction has one
 record, the same in every protocol, and a protocol draws the distinction exactly when it keeps that record.
 Every record a protocol keeps is the record of some tested distinction or family of tested distinctions,
 and is used for it. Every process pays epsilon for each record it keeps, and nothing else, where epsilon is
 positive and fixed by the context. In every context some protocol draws no distinction. The occupant draws
 exactly its family, and every part of that family is drawn alone by some protocol. A process that keeps no
 record costs nothing. A process that keeps no record changes nothing that is recorded." Against revision
 2026-11-18.3, six sentences are replaced by four and three are kept word for word. The six that are no
 longer sentences of the inputs: "Each record carries a cost. What a set of records is sufficient for does
 not depend on the protocol that keeps it. The occupant holds its distinctions with exactly the records they
 need, and its bill is the cost of those records. The same is true of every part of it: any family of its
 distinctions is held with exactly the records that family needs, at exactly their cost, and there is no
 cheaper way to hold that family. Epsilon is the unit of the occupant: each record it keeps costs epsilon,
 the floor of its context. Holding nothing costs nothing." B03 and B05 are retired as inputs and are kept in
 the inputs file as derived statements. B07a and B07b each gain a note, note_20261120_protocol_binding;
 their wording, scope and forms are unchanged. B01, B02 and B04 are unchanged. The commitments are six: B01,
 B02, B04, B06, B07a, B07b. The gate policy on the build machine is policy_revision 2026-11-20.inputs.1
 (sha256 5e9f3ec3cfa6c9a0a0b28549d13370c31ef78de38272ac6391efeac472f9a4aa) and requires this revision
 (INSTALL_RECEIPT_GATE_POLICY_2026-11-20.inputs.1_2026-11-20).
 HOW TO READ THE REST OF THIS HEADER: it named revision 2026-11-14.1 and is left as written, any earlier
 entries "restated" below included. Where it names revision 2026-11-14.1 or an earlier one as the revision
 in force, that is no longer so: the revision in force is 2026-11-20.2. Where it counts eight commitments,
 eight inputs or eight declared forms: there are now six commitments. The declared forms of B03 and B05 are
 unchanged and are now forms of derived statements. Where it calls B03 or B05 an input, or takes the
 declared form of either as a hypothesis: the installed file says of B03, and in the same words of B05, "A
 dependency on B03 is a dependency on its declared form, which is unchanged. From revision 2026-11-20.2 that
 form is a derived statement and not an input. The derivation is a draft and is not certified: until it is
 admitted through the gate, a node that consumes B03 is conditional on it. Resolve it before foundation
 certification. Do not treat an old use of B03 as a use of B06." Where it speaks of B06 by a count of its
 sentences or by their numbers, of the occupant statement, of the amended B06, or of a sentence of B06 as an
 input: that is B06 as it stood at the revision the header then named, and B06 now reads as quoted above. A
 statement here that takes one of the six replaced sentences as a premise stays true as a conditional;
 whether it follows from the reduced B06 is NOT SAID by this entry (for what used them see
 MEMO_pullbacks_passes119_and_120_what_used_the_dropped_sentences_and_one_world_for_all_eleven_2026-11-18 in
 Notes). Where it says of a sentence that is in B06 as quoted above that it is proposed, a ruling carried as
 a named hypothesis, NOT RULED, not installed or not an input: that is no longer so, for that sentence as
 worded above and for no typing of it. Where it takes the reading of B02's first sentence as first recorded
 (the distinctions of a context are complete: potential states that every distinction reads alike have the
 same continuation profile; the physical objects of a context correspond one to one with the combinations of
 sides of its distinctions) as a reading of the inputs: from revision 2026-11-18.2 the inputs do not assert
 it. A statement that takes it as a premise stays true as a conditional. A supplied world in which it holds
 is not excluded: the scoped reading adds no constraint. THE NEW SENTENCES OF B06 HAVE NO CERTIFIED LEAN
 FORM: the forms the inputs file names for the reduced B06 are drafts of the two seats, marked
 PROPOSED_NOT_CERTIFIED, and the Lean that derives the declared forms of B03 and B05 is a draft and is not
 gated. NOTHING in this entry says that a theorem of this file follows from the inputs at revision
 2026-11-20.2, or that a supplied world of this file is a world of them: each theorem stands as before, on
 its named hypotheses or on its supplied world, and a supplied world that breaks a sentence of the inputs at
 revision 2026-11-20.2 is not a world of the inputs at that revision, whatever this header says of an
 earlier one. The gate policy says of the move to this revision: "immutable; dependency compatibility must
 be established separately; no stale-basis waiver". This entry establishes no such compatibility. Proposed
 revision 2026-11-20.3 (one further note on each of B07a and B07b) is NOT installed.
 THIS FILE IS ONE OF THE NINETEEN RELEASED FOR THE SPINE PATH (K1, by the author's word of 2026-11-16 15:09
 HST: RULING_calls_5_to_12_as_advised_2026-11-16). That release was of the bytes then, which are the bytes
 kept in Old/ as named above. The bytes as restated here are not released. This entry restates the revision
 named and nothing more: the node header is set at the builder seat's intake, which is not made; the gate
 and the auditor's read are still to come, and the gate policy's "no stale-basis waiver" is theirs to meet.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-15 09:39 HST: "It is the same", in answer to this seat's question "is a recorded
 distinction the same thing held and read, so that the exchange of the two roles is the identity?"
 (TEE_UP_K1_ordered_score_2026-11-15, option A). RULING_recorded_distinction_held_and_read_2026-11-15.
 Paper 5 Supplement v7.33:312-334 (the scalar ledger does not determine the ordered score), 353-382 (the
 ordered-score theorem; the alternating part "may be nonzero"), 3038-3041 (K1), 70 and 3101-3104 (the ledger
 does not depend on Held orientation). The builder seat's Def_APFPaper5_K1_OrderedScore (the typed
 hypotheses), Thm_APFPaper5_K1_bilinearization and Thm_APFPaper5_K1_record_book_table.
standing:
 - The identification is the author's ruling. It is carried here in two places and nowhere else: one
   vector, markClass, is the class of a distinction held and of the same distinction read; and the exchange
   of the two roles is the identity map.
 - The score is the author's ruling B and "counted" is the author's ruling A, as typed in
   Def_APFPaper5_K1_SourcePartyScore.
consumes_inputs: none. No declared input is used as a hypothesis and none is proved.
theorems:
 - (tableForm_markClass, table_linearizes) the form of a table reproduces the table on the classes of the
   marks: the first typed hypothesis of K1.
 - (nondegenerate_of_faithful_identity) with the identity as exchange, a faithful diagonal gives a
   nondegenerate pairing, so there is no radical to quotient by.
 - (orientationForm_zero_of_symm, ledgerForm_eq_of_symm) for a symmetric table the orientation part is zero
   and the ledger form is the form itself.
 - (sourcePartyScore_symm) the ruled score of two distinctions is the same in either order.
 - (source_counted_family_meets_all_of_K1_with_identity_exchange) all of the above for the ruled score of a
   counted family on any source data of the declared forms, for any cost of records that is never negative.
not claimed:
 - An ordered score with a nonzero orientation part. Under the ruling K1 hands K3 no orientation.
 - That the score is separately additive under a coarse-graining of classes, or the construction of the
   classes from a score table by linearization. The classes here are the combinations of the counted
   distinctions, taken as given.
 - That a region's distinctions are counted, or what a record costs.
 - Anything about a hold, a turn, reversal or K3. No lane. No claim that the transfer is forced, that the
   carrier gap is closed or narrowed, or that Born is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Theorems.Thm_APFPaper5_K1_own_record_family_identity_exchange
import Theorems.Thm_APFPaper5_K1_source_counted_family

set_option autoImplicit false

open APFPaper1 APFPaper1.Source

namespace APFPaper5.K1

section Source

variable {D P R Record : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq D]
  [Fintype Record]

/-- If a distinction recorded is the same thing held and read, so that the exchange of the two roles is
the identity, every typed hypothesis of K1 holds for the ruled score of a counted family on source data
of the declared forms: the form reproduces the score, is bilinear and nondegenerate, and has a faithful
nonnegative diagonal. Its orientation part is zero and its ledger form is the form itself. -/
theorem source_counted_family_meets_all_of_K1_with_identity_exchange (w : Record → ℝ)
    (hw : ∀ a, 0 ≤ w a) (wholeResource : P → R) (calibration : R → NNReal)
    (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (usesToRealize : P → D → Set Record → Prop) (tested : D → Prop) (C : ℝ) (dist : ι → D)
    (h : SourceCounted w wholeResource calibration maintained sufficient usesToRealize tested C
      dist) :
    Linearizes (VP := ι → ℝ) (VE := ι → ℝ)
        (fun e p : ι => sourcePartyScore w maintained sufficient usesToRealize dist e p)
        markClass markClass
        (tableForm (sourcePartyScore w maintained sufficient usesToRealize dist)) ∧
      IsBilinear (VP := ι → ℝ) (VE := ι → ℝ)
        (tableForm (sourcePartyScore w maintained sufficient usesToRealize dist)) ∧
      IsNondegenerate (VP := ι → ℝ) (VE := ι → ℝ)
        (tableForm (sourcePartyScore w maintained sufficient usesToRealize dist)) ∧
      FaithfulNonnegDiagonal
        (tableForm (sourcePartyScore w maintained sufficient usesToRealize dist))
        (LinearEquiv.refl ℝ (ι → ℝ)) ∧
      (∀ x y : ι → ℝ,
        orientationForm (tableForm (sourcePartyScore w maintained sufficient usesToRealize dist))
          (LinearEquiv.refl ℝ (ι → ℝ)) x y = 0) ∧
      ∀ x y : ι → ℝ,
        ledgerForm (tableForm (sourcePartyScore w maintained sufficient usesToRealize dist))
          (LinearEquiv.refl ℝ (ι → ℝ)) x y =
        tableForm (sourcePartyScore w maintained sufficient usesToRealize dist) x y := by
  have hK := source_counted_family_meets_K1 w hw wholeResource calibration maintained sufficient
    usesToRealize tested C dist h
  have hsymm := sourcePartyScore_symm w maintained sufficient usesToRealize dist
  exact ⟨table_linearizes _, hK.1, nondegenerate_of_faithful_identity _ hK.2, hK.2,
    orientationForm_zero_of_symm _ hsymm, ledgerForm_eq_of_symm _ hsymm⟩

end Source

end APFPaper5.K1

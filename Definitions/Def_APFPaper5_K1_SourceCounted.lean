/-
APF Foundation Ledger — definition node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-22; not
 gated, not reviewed, not released, not built in the ledger repo, not built on the build machine)
name: APFPaper5_K1_SourceCounted
title: On source data of the declared forms: a counted family, for a given cost of each record
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-22 10:36 HST: "Yes", in answer to this seat's "Shall I restate K1 that way, with
 `markClass` in its own file, and build bundle v59, yes or no?"
 (RULING_restate_K1_on_the_own_record_clause_with_markClass_in_its_own_file_and_build_bundle_v59_2026-11-22).
 Before it, 09:27 HST, to the builder seat: "k1 may NOT rest on a node that isnt live, k1 definition stands
 alone, I sign": that seat's record,
 RULING_K1_may_not_rest_on_a_node_that_is_not_LIVE_the_K1_definition_stands_alone_and_the_author_signs_2026-11-22.
 MOVED, NOT NEW. The definition below was typed on 2026-11-15 in Def_APFPaper5_K1_SourcePartyScore (the file of
 bundle v58, sha256 0411ad76dfd32290b535f2772b1aa00b83a0a28af3a3eeaf81985290b5095fc4, kept as
 Old/Def_APFPaper5_K1_SourcePartyScore_pre-restating_v59_2026-11-22.lean). It is unchanged, character for
 character: the text is cut from that file by position (Notes/bodies_v59.py.txt). It compiles to the same type
 and the same value as in bundle v58, compared by script
 (Notes/signatures_of_the_declarations_of_the_three_files_in_v58.txt and
 Notes/signatures_of_the_declarations_of_the_eight_files_in_v59.txt). It was moved so that the other five
 definitions of that file rest on no earlier node.
 "Counted" is the author's call 2 (2026-11-14 19:57 HST) with ruling A (2026-11-15 06:17 HST). On 2026-11-16 at
 10:59 HST he said "Yes" to this seat's question "Do you want K1 on the spine, with its score and "counted" as
 definition nodes?" (RULING_K1_goes_on_the_spine_with_its_score_and_counted_as_definition_nodes_2026-11-16).
 Paper 5 Supplement v7.33:3038-3041 (K1), read again on 2026-11-22: it asks for one completed ordered score, the
 typed boundary-role linear isomorphism and a faithful nonnegative diagonal. It names no condition on a family;
 the conditions here are the author's rulings.
standing:
 - SourceCounted: a DEFINITION. The author's call 2 and ruling A, typed for any cost of records. Not a new
   ruling.
 - IT RESTS ON Def_APFPaper1_FamilyCost. It names two symbols of that node, familyAdmissible and supportNovel,
   once each. By the ledger repository's records that node is uploaded and is not LIVE (BATCH_1_MANIFEST.json
   and RESUME.md, read on the build machine on 2026-11-22). By the author's word of 2026-11-22 09:27 HST, to the
   builder seat, "k1 may NOT rest on a node that isnt live": that seat's record,
   RULING_K1_may_not_rest_on_a_node_that_is_not_LIVE_the_K1_definition_stands_alone_and_the_author_signs_2026-11-22.
   So this file WAITS until that node is LIVE, and with it the two theorem files stated of a counted family:
   Thm_APFPaper5_K1_source_counted_family and Thm_APFPaper5_K1_identity_exchange.
 - No proof of K1 uses the two symbols. Every theorem that takes a counted family uses its last clause,
   SourceHasOwnPaidRecord, and nothing else.
consumes_inputs: none. No declared input is used and none is proved. The family-cost node is a definition node;
 the declared forms of B03 and B05 are written with it.
what this file does NOT say: that any family is counted; that "counted" follows from the declared inputs; what a
 record costs. A definition only; nothing is asserted to exist. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Definitions.Def_APFPaper5_K1_SourceScoreAndOwnRecord
import Definitions.Def_APFPaper1_FamilyCost

set_option autoImplicit false

open APFPaper1.Source

namespace APFPaper5.K1

variable {D P R Record : Type*}

/-- A counted family on source data, for a given cost of each record: within capacity, each member tested
and support-novel over the others, and each with a record of its own that costs something. -/
def SourceCounted {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq D] (w : Record → ℝ)
    (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (tested : D → Prop) (C : ℝ) (dist : ι → D) : Prop :=
  (familyAdmissible wholeResource calibration maintained sufficient usesToRealize C
        (Finset.univ.image dist) ∧
      (∀ i, tested (dist i)) ∧
      ∀ i, supportNovel wholeResource calibration maintained sufficient usesToRealize
        ((Finset.univ.erase i).image dist) (dist i)) ∧
    SourceHasOwnPaidRecord w maintained sufficient usesToRealize dist

end APFPaper5.K1

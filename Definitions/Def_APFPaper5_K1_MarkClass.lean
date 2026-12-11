/-
APF Foundation Ledger — definition node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-22; not
 gated, not reviewed, not released, not built in the ledger repo, not built on the build machine)
name: APFPaper5_K1_MarkClass
title: The class of a mark among the combinations of marks: one vector for the mark held and for the mark read
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-22 10:36 HST: "Yes", in answer to this seat's "Shall I restate K1 that way, with
 `markClass` in its own file, and build bundle v59, yes or no?"
 (RULING_restate_K1_on_the_own_record_clause_with_markClass_in_its_own_file_and_build_bundle_v59_2026-11-22).
 Before it, 09:27 HST, to the builder seat: "k1 may NOT rest on a node that isnt live, k1 definition stands
 alone, I sign": that seat's record,
 RULING_K1_may_not_rest_on_a_node_that_is_not_LIVE_the_K1_definition_stands_alone_and_the_author_signs_2026-11-22.
 That seat's record reads "k1 definition stands alone" as markClass in a definition file of its own, and this
 seat takes that reading.
 MOVED, NOT NEW. The definition below was typed on 2026-11-15 in Thm_APFPaper5_K1_identity_exchange (the file of
 bundle v58, sha256 f9347ca15ac30920a90e53daf3d5d76e9a1af0e7c7358f7350b8909b8bc620c9, kept as
 Old/Thm_APFPaper5_K1_identity_exchange_pre-restating_v59_2026-11-22.lean). It is unchanged, character for
 character: the text is cut from that file by position (Notes/bodies_v59.py.txt). It compiles to the same type
 and the same value as in bundle v58, compared by script
 (Notes/signatures_of_the_declarations_of_the_three_files_in_v58.txt and
 Notes/signatures_of_the_declarations_of_the_eight_files_in_v59.txt). Two audit agents, on 2026-11-22, found
 that a definition stood in a theorem file, where a cold review of definitions would not look for it.
 The identification it carries is the author's, 2026-11-15 09:39 HST: "It is the same", in answer to this seat's
 question "is a recorded distinction the same thing held and read, so that the exchange of the two roles is the
 identity?" (RULING_recorded_distinction_held_and_read_2026-11-15).
 Paper 5 Supplement v7.33:3038-3041 (K1), read again on 2026-11-22: it asks for one completed ordered score, the
 typed boundary-role linear isomorphism and a faithful nonnegative diagonal. It names no condition on a family;
 the conditions here are the author's rulings.
standing:
 - A DEFINITION: the vector with coefficient 1 at one mark and 0 elsewhere. This file imports
   Mathlib.Data.Real.Basic and nothing else.
 - The author's identification is carried in two places and nowhere else: here, where one vector serves for the
   mark held and for the mark read; and in Thm_APFPaper5_K1_own_record_family_identity_exchange, where the
   exchange of the two roles is the identity map.
consumes_inputs: none. No declared input is used and none is proved.
what this file does NOT say: that the classes of a score table are constructed from the table by linearization:
 they are the combinations of marks, taken as given. Anything about orientation. A definition only. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Mathlib.Data.Real.Basic

set_option autoImplicit false

namespace APFPaper5.K1

variable {ι : Type*} [DecidableEq ι]

/-- The class of a mark among the combinations of marks: coefficient 1 at that mark, 0 elsewhere. The
same vector serves for the mark held and for the mark read. -/
def markClass (i : ι) : ι → ℝ := fun k => if k = i then 1 else 0

end APFPaper5.K1

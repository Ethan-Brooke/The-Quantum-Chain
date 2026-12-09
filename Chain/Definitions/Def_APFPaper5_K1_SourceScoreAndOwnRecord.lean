/-
APF Foundation Ledger — definition node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-22; not
 gated, not reviewed, not released, not built in the ledger repo, not built on the build machine)
name: APFPaper5_K1_SourceScoreAndOwnRecord
title: On source data of the declared forms: the records a family needs, K1's score for a given cost of each record, and the clause that each member has a paid record of its own
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-22 10:36 HST: "Yes", in answer to this seat's "Shall I restate K1 that way, with
 `markClass` in its own file, and build bundle v59, yes or no?"
 (RULING_restate_K1_on_the_own_record_clause_with_markClass_in_its_own_file_and_build_bundle_v59_2026-11-22).
 Before it, 09:27 HST, to the builder seat: "k1 may NOT rest on a node that isnt live, k1 definition stands
 alone, I sign": that seat's record,
 RULING_K1_may_not_rest_on_a_node_that_is_not_LIVE_the_K1_definition_stands_alone_and_the_author_signs_2026-11-22.
 MOVED, NOT NEW. The five definitions below were typed on 2026-11-15 in Def_APFPaper5_K1_SourcePartyScore (the
 file of bundle v58, sha256 0411ad76dfd32290b535f2772b1aa00b83a0a28af3a3eeaf81985290b5095fc4, kept as
 Old/Def_APFPaper5_K1_SourcePartyScore_pre-restating_v59_2026-11-22.lean). Each is unchanged, character for
 character: the text is cut from that file by position (Notes/bodies_v59.py.txt). Each compiles to the same type
 and the same value as in bundle v58, compared by script
 (Notes/signatures_of_the_declarations_of_the_three_files_in_v58.txt and
 Notes/signatures_of_the_declarations_of_the_eight_files_in_v59.txt). They were moved so that the score and the
 own-record clause rest on no earlier node: this file imports Def_APFPaper5_K1_PartyScore and
 Mathlib.Data.Finset.Image and nothing else. The sixth definition of that file, SourceCounted, names the shared
 family-cost node and is now in Def_APFPaper5_K1_SourceCounted.
 The score is the author's ruling B (2026-11-14 22:13 HST) with "party to" (2026-11-15 05:07 HST). The
 own-record clause is his ruling A (2026-11-15 06:17 HST), which made it part of what "counted" means.
 RULING_ledger_item_by_item_and_the_goal_2026-11-15 (the K layer on the foundation's own data).
 Paper 5 Supplement v7.33:3038-3041 (K1), read again on 2026-11-22: it asks for one completed ordered score, the
 typed boundary-role linear isomorphism and a faithful nonnegative diagonal. It names no condition on a family;
 the conditions here are the author's rulings.
standing:
 - SourceServes, sourceNeeds, sourceKeeps: DEFINITIONS in the vocabulary of the declared forms and nothing else.
 - SourceServes says what the serving clause of the shared family cost says, word for word, and does not import
   that node (Def_APFPaper1_FamilyCost): one clause of the source, typed in two files. This file is to be read
   against the Supplement and not against that node.
 - sourcePartyScore: the author's ruling B, typed for any cost of records. Not a new ruling.
 - SourceHasOwnPaidRecord: the author's ruling A, typed for any cost of records. Not a new ruling. It is the
   last clause of "counted" and the only clause that K1's theorems use.
consumes_inputs: none. No declared input is used and none is proved.
what this file does NOT say: that any family has the own-record clause; that any family is counted; what a
 record costs; anything about orientation or the role exchange. Definitions only; nothing is asserted to exist.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Definitions.Def_APFPaper5_K1_PartyScore
import Mathlib.Data.Finset.Image

set_option autoImplicit false

namespace APFPaper5.K1

variable {D P R Record : Type*}

/-- A protocol serves a family: for each member it maintains a set of records sufficient for it and uses
it. This is the serving clause of the declared family cost, word for word. -/
def SourceServes (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (usesToRealize : P → D → Set Record → Prop) (p : P) (S : Finset D) : Prop :=
  ∀ d ∈ S, ∃ sigma : Set Record,
    sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma

/-- The records a family needs: those that every protocol serving the family maintains. -/
def sourceNeeds (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (usesToRealize : P → D → Set Record → Prop) (S : Finset D) : Set Record :=
  {a | ∀ p : P, SourceServes maintained sufficient usesToRealize p S → a ∈ maintained p}

/-- The keeping rule of the source data on an indexed family: a record is kept by a set of indices when
the family of their distinctions needs it. -/
noncomputable def sourceKeeps {ι : Type*} [DecidableEq D] (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (dist : ι → D) (S : Finset ι) (a : Record) : Bool :=
  @decide (a ∈ sourceNeeds maintained sufficient usesToRealize (S.image dist))
    (Classical.propDecidable _)

/-- K1's score on source data (ruling B), for a given cost of each record: the total cost of the records
both distinctions are party to. -/
noncomputable def sourcePartyScore {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq D]
    [Fintype Record] (w : Record → ℝ) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (dist : ι → D) (i j : ι) : ℝ :=
  partyScore w (sourceKeeps maintained sufficient usesToRealize dist) i j

/-- The own-record clause on source data, for a given cost of each record: held alone, each member needs
a record of positive cost that the others together do not need. -/
def SourceHasOwnPaidRecord {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq D] (w : Record → ℝ)
    (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (usesToRealize : P → D → Set Record → Prop) (dist : ι → D) : Prop :=
  ∀ i, ∃ a, 0 < w a ∧ a ∈ sourceNeeds maintained sufficient usesToRealize {dist i} ∧
    a ∉ sourceNeeds maintained sufficient usesToRealize ((Finset.univ.erase i).image dist)

end APFPaper5.K1

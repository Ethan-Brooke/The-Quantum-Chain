/-
RE-HEADED AGAIN 2026-11-15 06:20 HST by the seat that wrote this file. Only this block is new. The block
of 2026-11-14 22:05 HST, the original header and all code are unchanged. Where they differ from this
block, this block governs. Pre-edit copy: bundle v30 (sha256 b6845749...70001205) and Old/.
 - RULED SINCE (the author), 2026-11-14 22:13 HST, B: with a joint record present the score is the cost of
   the records both distinctions are party to (Def_APFPaper5_K1_PartyScore,
   Def_APFPaper5_K1_LedgerPartyScore). ledgerScore here, the shared cost, is the score where no joint
   record is present.
 - RULED SINCE (the author), 2026-11-15 06:17 HST, A: "counted" includes the own-record clause.
   LedgerCounted here is "counted" as first typed for call 2. What "counted" means now is Counted in
   Def_APFPaper5_K1_Counted, which is LedgerCounted together with that clause.
 - "NO LONGER THE ROUTE" in the block below speaks of the shared-cost route of pass 29. The ruled score is
   typed on this record ledger, so these ledger files are in use again. The ledger is still NOT installed.
 - Unchanged: no lane; no claim that the transfer is forced, that the carrier gap is closed or narrowed, or
   that Born is derived.
---- block of 2026-11-14 22:05 HST and original header follow ----
RE-HEADED 2026-11-14 22:05 HST by the seat that wrote this file. Only this block is new. The original
header below it and all code are unchanged. Where the original header differs from this block, this block
governs. Pre-edit copy: bundle v26 (sha256 ddb8d23e...9bbc6f9a) and Old/ in the working tree.
 - THE AUTHOR, 20:26 HST: "The record ledger can be derived - each item in it". The ledger is NOT to be
   installed as a definition in the inputs file. The proposal of 20:19 HST is on hold and should not be
   installed as it stands.
 - NO LONGER THE ROUTE. Pass 29 (Thm_APFPaper5_K1_cost_book) derives a book of records from any cost, and
   the K1 statement for a counted family then needs the declared B05 and "no record needed by two or more
   has negative cost". It does not need the availability sentence. The ledger files are a special case,
   kept for reference.
 - The author's call 4 of 19:57 HST (availability as an input line) stands until he changes it. K1 no
   longer needs it.
 - CALL 1 (the shared cost is the score) IS UNDER A TEE-UP for families with a joint record:
   TEE_UP_K1_score_with_joint_records_2026-11-14.
 - Unchanged: no lane; no claim that the transfer is forced, that the carrier gap is closed or narrowed, or
   that Born is derived.
---- original header (pass 28, after 20:09 HST) follows ----
APF Foundation Ledger — definition node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-14; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFPaper5_K1_LedgerScore
title: On a record ledger: the ledger form of the score of two families is their shared cost; a counted family is a finite family within capacity, tested, each member support-novel over the others; and the availability sentence
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: RULING_K1_tie_in_calls_1_to_4_2026-11-14 (the author, 19:57 HST): call 1 (the shared cost is the
 ledger form, the symmetric part, of the K layer's score off the record-book side), call 2 (what "counted"
 means), call 4 (availability is to be an input line). Def_APFPaper1_RecordLedger (this seat).
 Def_APFPaper5_K1_SharedCost (builder seat).
standing:
 - ledgerScore: a DEFINITION, adopted by the author as call 1. A choice of a score from ledger objects,
   not a consequence of any input. Orientation (the alternating part of an ordered score) is not ruled.
 - LedgerCounted: a DEFINITION, adopted by the author as call 2. Said of the family in hand.
 - LedgerAvailable: NOT A DEFINITION OF ANYTHING THAT HOLDS BY CONSTRUCTION. It is the availability
   sentence written out so that theorems can name it: every family within capacity has a protocol keeping
   exactly what it needs. It claims that protocols exist. By the author's ruling on call 4 it is to be an
   input line, the author's to install. Until then every theorem that uses it takes it as a hypothesis.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Definitions.Def_APFPaper1_RecordLedger
import Definitions.Def_APFPaper5_K1_SharedCost
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

open APFPaper1 APFPaper1.Source

namespace APFPaper5.K1

variable {D P Record : Type*}

/-- The ledger form of the score of two families: their shared cost. -/
noncomputable def ledgerScore [DecidableEq D] (L : RecordLedger D P Record) (S T : Finset D) : ℝ :=
  sharedCost L.familyCost S T

/-- The availability sentence: every family within capacity has a protocol that keeps exactly the records
the family needs and serves the family. -/
def LedgerAvailable [DecidableEq Record] (L : RecordLedger D P Record) (C : ℝ) : Prop :=
  ∀ S : Finset D,
    familyAdmissible L.wholeResource L.calibration L.maintained L.sufficient L.usesToRealize C S →
    ∃ p : P, L.kept p = S.biUnion L.needsFin ∧ ∀ d ∈ S, ∃ sigma : Set Record,
      sigma ⊆ L.maintained p ∧ L.sufficient p sigma d ∧ L.usesToRealize p d sigma

/-- A counted family: finite, within capacity, each member tested and support-novel over the others. -/
def LedgerCounted {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq D]
    (L : RecordLedger D P Record) (tested : D → Prop) (C : ℝ) (dist : ι → D) : Prop :=
  familyAdmissible L.wholeResource L.calibration L.maintained L.sufficient L.usesToRealize C
      (Finset.univ.image dist) ∧
    (∀ i, tested (dist i)) ∧
    ∀ i, supportNovel L.wholeResource L.calibration L.maintained L.sufficient L.usesToRealize
      ((Finset.univ.erase i).image dist) (dist i)

end APFPaper5.K1

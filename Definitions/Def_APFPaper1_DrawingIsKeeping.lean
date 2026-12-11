/-
APF Foundation Ledger — definition node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-17; not
 gated, not reviewed, not released, not built on the build machine, in no bundle)
name: APFPaper1_DrawingIsKeeping
title: A candidate single item for B06 beyond instantiation, typed on protocols: to draw a distinction is to keep its record, at epsilon
inputs_revision: 2026-11-17.4
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-17. 22:02 HST: "Occupancy reads like a bit of a kink drawer. Much of what's there
 should be. Derivation of something more primitive. I think we should dig in here- we can reduce occupancy
 to three items". 22:09 HST: "Can we reduce further? 1 would be best". 22:12 HST: "Yes, exactly", in answer
 to "Is \"to draw a distinction is to keep its record\" the primitive you have in mind?"
 (RULING_to_draw_a_distinction_is_to_keep_its_record_2026-11-17).
 Consulted before typing. Paper 1 Supplement v9.28: 1850 (a structural alignment is what the substrate is
 actually holding); 1873-1885 (occupancy, the explicit operational commitment); 1919 ("Holding a
 structural alignment costs nothing once it is instantiated; moving between two admissible alignments is
 what gets charged"); 2625 (the support assignment of a protocol maps each distinction to the set of
 maintained records the protocol uses to realize it: support is protocol-relative); 2628-2640 ("Minimizer
 nonuniqueness: two distinctions may share one record in one near-optimal protocol and use distinct
 records in another equally near-optimal protocol"); 3611-3613 (two discriminators read two digits of one
 maintained register: several distinctions may ride one record). Codebank: drawn_content_readings.py (a
 functional from banked representation content to readings; far downstream of records);
 occupant_cost_selection.py (an A2 selection, "does not derive the QAC"); nothing found that states the
 identification. Existing Lean: Def_APFPaper5_K1_SourcePartyScore (SourceServes, sourceNeeds);
 Def_APFPaper1_OccupantOf (IsOccupantOf); the typed candidates for B06's sentences 5 to 13.
standing: DEFINITIONS ONLY. A CANDIDATE. The author named the primitive in words; this typing of it is this
 seat's and is NOT RULED. Nothing here is an input, and nothing is proposed for the inputs by this file.
fidelity:
 (a) Typed on protocols, the source data of the declared forms: what a protocol maintains, what is
     sufficient, what it uses, what it bills. Nothing here speaks of words, steps or states. So B06's
     sentence 12 ("changes nothing that is recorded") is outside what this typing can reach.
 (b) "Its record" is typed through what a family NEEDS: the records every protocol that draws the family
     maintains (sourceNeeds). That makes the record of a distinction the same in every protocol. The
     Supplement lets support be protocol-relative (2625, 2628-2640). This typing is stronger than the
     Supplement there, and it fails in the two-ways world.
 (c) Several distinctions may need the same record (Supplement 3611-3613). Nothing here says a record
     belongs to one distinction only.
 (d) "At epsilon" is typed as: the bill of a protocol is epsilon for each record it maintains, and nothing
     else. That contains the bill as a sum, which the author kept out of the inputs on 2026-11-17 04:25
     HST.
not_claimed: that any of these holds of the physical data; that the author means this typing; that B06
 reduces to it. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived.
-/
import Definitions.Def_APFPaper5_K1_SourcePartyScore

set_option autoImplicit false

open APFPaper5.K1

namespace APFPaper1.Source

section
variable {D P R Record : Type*}
variable (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
  (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)

/-- To keep its record is to draw it: a protocol that maintains every record a family needs draws the
family. -/
def KeepingDraws : Prop :=
  ∀ (p : P) (S : Finset D), sourceNeeds maintained sufficient usesToRealize S ⊆ maintained p →
    SourceServes maintained sufficient usesToRealize p S

/-- Every record kept is the record of something drawn: it is needed by some nonempty family of tested
distinctions that the protocol draws. -/
def EveryRecordIsDrawn (tested : D → Prop) : Prop :=
  ∀ (p : P) (r : Record), r ∈ maintained p → ∃ S : Finset D, S.Nonempty ∧ (∀ d ∈ S, tested d) ∧
    SourceServes maintained sufficient usesToRealize p S ∧
    r ∈ sourceNeeds maintained sufficient usesToRealize S

/-- At epsilon: what a protocol maintains is a finite set of records, and its bill is epsilon for each of
them and nothing else. -/
def BillIsEpsilonPerRecord (kept : P → Finset Record) (eps : ℝ) : Prop :=
  (∀ p : P, maintained p = (↑(kept p) : Set Record)) ∧
    ∀ p : P, (calibration (wholeResource p) : ℝ) = eps * ((kept p).card : ℝ)

/-- The candidate: to draw a distinction is to keep its record, at epsilon. -/
def DrawingIsKeeping (tested : D → Prop) (kept : P → Finset Record) (eps : ℝ) : Prop :=
  KeepingDraws maintained sufficient usesToRealize ∧
    EveryRecordIsDrawn maintained sufficient usesToRealize tested ∧
    0 < eps ∧ BillIsEpsilonPerRecord wholeResource calibration maintained kept eps

end

end APFPaper1.Source

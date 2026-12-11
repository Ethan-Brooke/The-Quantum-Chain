/-
APF Foundation Ledger — definition node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-16; not
 gated, not reviewed, not released, not built in the ledger repo, not built on the build machine)
name: APFPaper5_K1_LeastBill
title: The least bill: one cost a record carries on any source data, the least bill among the protocols that maintain it
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-16 11:20 HST: "Yes", in answer to this seat's "Shall I make the cut?"
 (RULING_make_the_cut_for_K1_on_the_spine_2026-11-16).
 MOVED, NOT NEW. The one definition below was typed on 2026-11-15 in Def_APFPaper5_K1_SourcePartyScore
 (pre-cut sha256 a270c067117d18605b6244c88b71b3763a0766d3f77399fc61b10c063c080345, kept in Old/). It is
 unchanged, character for character. It was moved so that the definition nodes of the score and of
 "counted" do not carry it.
 Paper 1 Supplement v9.28:2197-2221 (a protocol carries a resource load, a calibration values it, and the
 cost of a distinction is the least calibrated load of a protocol realizing it) and 1787-1788.
standing: A DEFINITION, NEW AND NOT RULED. One way to say what a record costs from the source data alone.
 It has the form of the declared cost of a distinction. Whether it is what "the cost of a record" means is
 the author's call. The K1 node does not use it: K1's typed conditions hold for every cost of records that
 is never negative. The occupant statement, which is NOT installed, would make the cost epsilon a record,
 and the least bill would then not be needed.
what leastBill is and is not:
 - It is never negative. A record that no protocol maintains gets zero, by the convention of the infimum
   in the reals; the Supplement's convention at 1788 gives plus infinity for an empty class.
 - On a record ledger it is at least the ledger's cost of a record some protocol keeps, and equal to it
   when some protocol keeps the record alone (cost_le_leastBill, leastBill_eq_cost_of_kept_alone, in
   Thm_APFPaper5_K1_on_source_data). Where a record cannot be kept alone, its least bill includes the cost
   of its company.
 - It assumes no law on a bill: not that a bill is a sum over records, and not that two protocols keeping
   the same records bill the same.
what this file does NOT say: that the least bill is the cost of a record in the sense of any paper. A
 definition only; nothing is asserted to exist. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Definitions.Def_APFPaper5_K1_SourcePartyScore

set_option autoImplicit false

open APFPaper1.Source

namespace APFPaper5.K1

variable {D P R Record : Type*}

/-- One cost a record carries on any source data: the least bill among the protocols that maintain it
(the infimum; zero when no protocol maintains it). -/
noncomputable def leastBill (wholeResource : P → R) (calibration : R → NNReal)
    (maintained : P → Set Record) (a : Record) : ℝ :=
  sInf {c : ℝ | ∃ p : P, a ∈ maintained p ∧ (calibration (wholeResource p) : ℝ) = c}

end APFPaper5.K1

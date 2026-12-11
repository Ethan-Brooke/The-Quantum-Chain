/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-16; not
 gated, not reviewed, not released, not built in the ledger repo, not built on the build machine)
name: APFPaper5_K1_party_score_of_own_record
title: K1's typed conditions for the party score of any keeping rule, from one premise: each mark has a record of positive cost to which it alone is party
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-16 11:20 HST: "Yes", in answer to this seat's "Shall I make the cut?"
 (RULING_make_the_cut_for_K1_on_the_spine_2026-11-16). Before it, 10:59 HST: "Yes" to K1 on the spine with
 its score and "counted" as definition nodes
 (RULING_K1_goes_on_the_spine_with_its_score_and_counted_as_definition_nodes_2026-11-16).
 MOVED, NOT NEW. The one theorem below was typed on 2026-11-15 in Thm_APFPaper5_K1_ledger_party_score
 (pre-cut sha256 19932323ca9bc3929ce337b30dcb27ca42f759b1c4a87a7627abad8aa1f9950c, kept in Old/). Its
 statement and its proof are unchanged, character for character. It was moved so that the K1 node on the
 foundation's own data no longer imports the record ledger.
 The score is the author's ruling B (2026-11-14 22:13 HST) with "party to" as confirmed 2026-11-15 05:07
 HST, typed in Def_APFPaper5_K1_PartyScore. Builder seat: record_book_table_satisfies_K1.
standing: A THEOREM ON DEFINITIONS. It speaks of any keeping rule. No record ledger, no source data and no
 declared input enters.
consumes_inputs: none.
theorem:
 - (partyScore_meets_K1_of_own_record) if no record has negative cost and each mark has a record of
   positive cost to which it alone is party, the table form of the party score is bilinear and has a
   faithful nonnegative diagonal with the identity as exchange.
not claimed: that any mark has such a record; that the premise is needed (the exact condition is
 partyScore_faithful_iff, in Thm_APFPaper5_K1_ledger_party_score); anything about orientation. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Definitions.Def_APFPaper5_K1_PartyScore
import Theorems.Thm_APFPaper5_K1_record_book_table

set_option autoImplicit false

namespace APFPaper5.K1

section AnyRule
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [Fintype W]

/-- K1's typed conditions for the party score of any keeping rule: no record of negative cost, and each
mark has a record of positive cost to which it alone is party. -/
theorem partyScore_meets_K1_of_own_record (w : W → ℝ) (hw : ∀ a, 0 ≤ w a)
    (keeps : Finset ι → W → Bool)
    (hown : ∀ i, ∃ a, 0 < w a ∧ PartyTo keeps i a ∧ ∀ j, PartyTo keeps j a → j = i) :
    IsBilinear (VP := ι → ℝ) (VE := ι → ℝ) (tableForm (partyScore w keeps)) ∧
      FaithfulNonnegDiagonal (tableForm (partyScore w keeps)) (LinearEquiv.refl ℝ (ι → ℝ)) := by
  have hsingle : ∀ i, ∃ a, 0 < w a ∧ ∀ j, partyMark keeps j a = decide (j = i) := by
    intro i
    obtain ⟨a, hpos, hi, honly⟩ := hown i
    refine ⟨a, hpos, fun j => ?_⟩
    unfold partyMark
    by_cases hji : j = i
    · rw [hji, @decide_eq_true _ (Classical.propDecidable _) hi]
      exact (decide_eq_true rfl).symm
    · rw [@decide_eq_false _ (Classical.propDecidable _) (fun h => hji (honly j h))]
      exact (decide_eq_false hji).symm
  have h : partyScore w keeps = atomTable w (partyMark keeps) := rfl
  rw [h]
  exact record_book_table_satisfies_K1 w hw (partyMark keeps) hsingle

end AnyRule

end APFPaper5.K1

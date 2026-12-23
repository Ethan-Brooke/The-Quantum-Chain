/-
name: APFAuditor_the_draws_an_entry_allows_are_the_parts_of_what_reads_marked_and_the_comparison_is_the_same_for_equivalent_families_with_one_reference
title: The draws an entry allows are the parts of what reads marked, and the comparison is the same for equivalent families with one reference
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 284, Closet auditor branch commit a9cab23da, 22 December 2026, in answer to Sib 661 and MSG builder 618; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. allOffers: after the word of an entry, a set of outputs can be drawn exactly when all of it reads marked.
 2. sameQuestion: let two families be strongly equivalent, let any closed families stand before and after them, and let two merged preparations have
    the same joint counts. Then the effects are one, both reference sums are above nought, and the two ratios are equal, with
    the reference fixed.
note: The Auditor: a raw total of the members' bills, not centred, need not descend. One bound variable is renamed Un, as the gate asks. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFAuditor_each_entry_of_K2s_comparison_is_one_full_run_from_the_seat_on_the_same_rings_and_the_ratio_of_the_two_sums_is_the_states_reading
import Theorems.Thm_APFAuditor_with_the_holds_of_a_test_fixed_before_the_preparation_one_greatest_draw_is_admitted_and_its_bill_is_the_score_less_half_of_the_whole
import Definitions.Def_APFAuditor_TheFullWordOfOneEntryFromTheSeatWhatItDrawsWhatItPaysAndTheTableOfAFamily

set_option autoImplicit false

namespace APFAuditor.Fixed284

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

variable {n : ℕ} (m : Made) (e : NNReal) (C : ℕ → NNReal)
  (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
  (T : Outs n → List (Hold n)) (hT : ∀ q, Tests (T q) q)

include hC in
theorem allOffers (q : Outs n) (w : List (RMove n)) (p : Outs n) (D : Finset (Rd n)) :
    CtM m e C n (seatM m n) ⟨n, testWord (moves T q w p) D⟩ ↔ D ⊆ selected T q w p := by
  rw [APFAuditor.Fixed279.exactMenu m e C hC _ _ rfl,
    show readAgainst (m.outs n (seatM m n).1) = fun _ => true from funext (seatM_reads m n)]
  exact Iff.rfl

include hT in
theorem sameQuestion (he : 0 < e) (L : ℕ) (hL : 1 ≤ L) (P Q : Prep n)
    (hp : ∀ i, oriented P.1 i = oriented Q.1 i)
    (S S' : List (List (RMove n))) (hs : StrongEq (e : ℝ) T S S')
    (V Un : List (List (RMove n))) :
    let R := reference n L
    let t := through V S Un
    let t' := through V S' Un
    effectAt L t = effectAt L t' ∧
    (0 < table e T P.1 (R ++ R) ∧ 0 < table e T Q.1 (R ++ R)) ∧
    table e T P.1 (R ++ t) / table e T P.1 (R ++ R) =
      table e T Q.1 (R ++ t') / table e T Q.1 (R ++ R) := by
  intro R t t'
  have er : (0 : ℝ) < e := by exact_mod_cast he
  have hg := (strong_equivalence_is_a_congruence _ er T hT S S' hs).1 V Un
  have a := a_question_descends _ er T hT L t t' hg P.1 Q.1 hp
  have b := compareBills e T hT he L hL P t
  have c := compareBills e T hT he L hL Q t'
  exact ⟨a.2.2.1, ⟨b.1,c.1⟩, b.2.1.trans (a.2.1.trans c.2.1.symm)⟩

end APFAuditor.Fixed284

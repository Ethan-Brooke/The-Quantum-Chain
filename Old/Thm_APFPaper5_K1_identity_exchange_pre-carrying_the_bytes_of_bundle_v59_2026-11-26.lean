/-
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
inputs_revision: 2026-11-14.1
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
import Theorems.Thm_APFPaper5_K1_source_counted_family
import Theorems.Thm_APFPaper5_K1_record_book_table

set_option autoImplicit false

open APFPaper1 APFPaper1.Source

namespace APFPaper5.K1

section Table

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The class of a mark among the combinations of marks: coefficient 1 at that mark, 0 elsewhere. The
same vector serves for the mark held and for the mark read. -/
def markClass (i : ι) : ι → ℝ := fun k => if k = i then 1 else 0

/-- The form of a table, on the classes of two marks, is the table's entry. -/
theorem tableForm_markClass (G : ι → ι → ℝ) (i j : ι) :
    tableForm G (markClass i) (markClass j) = G i j := by
  unfold tableForm markClass
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [hl]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- K1's first clause in the builder seat's typing: the form of a table reproduces the table on the
classes of the marks. -/
theorem table_linearizes (G : ι → ι → ℝ) :
    Linearizes (VP := ι → ℝ) (VE := ι → ℝ) (fun e p : ι => G e p) markClass markClass
      (tableForm G) :=
  fun e p => tableForm_markClass G e p

omit [DecidableEq ι] in
/-- With the identity as exchange, a faithful diagonal leaves no combination paired to zero with
everything. -/
theorem nondegenerate_of_faithful_identity (G : ι → ι → ℝ)
    (h : FaithfulNonnegDiagonal (tableForm G) (LinearEquiv.refl ℝ (ι → ℝ))) :
    IsNondegenerate (VP := ι → ℝ) (VE := ι → ℝ) (tableForm G) :=
  ⟨fun e he => h.2 e (he e), fun p hp => h.2 p (hp p)⟩

omit [DecidableEq ι] in
/-- With the identity as exchange, the orientation part of a symmetric table is zero. -/
theorem orientationForm_zero_of_symm (G : ι → ι → ℝ) (hG : ∀ i j, G i j = G j i) (x y : ι → ℝ) :
    orientationForm (tableForm G) (LinearEquiv.refl ℝ (ι → ℝ)) x y = 0 := by
  unfold orientationForm
  have h : tableForm G ((LinearEquiv.refl ℝ (ι → ℝ)) x) y =
      tableForm G ((LinearEquiv.refl ℝ (ι → ℝ)) y) x := tableForm_symm G hG x y
  rw [h]
  ring

omit [DecidableEq ι] in
/-- With the identity as exchange, the ledger form of a symmetric table is the table's own form. -/
theorem ledgerForm_eq_of_symm (G : ι → ι → ℝ) (hG : ∀ i j, G i j = G j i) (x y : ι → ℝ) :
    ledgerForm (tableForm G) (LinearEquiv.refl ℝ (ι → ℝ)) x y = tableForm G x y := by
  unfold ledgerForm
  have h : tableForm G ((LinearEquiv.refl ℝ (ι → ℝ)) y) x =
      tableForm G ((LinearEquiv.refl ℝ (ι → ℝ)) x) y := tableForm_symm G hG y x
  rw [h]
  show (tableForm G x y + tableForm G x y) / 2 = tableForm G x y
  ring

end Table

section Source

variable {D P R Record : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq D]
  [Fintype Record]

/-- The score of two distinctions is the same in either order. -/
theorem sourcePartyScore_symm (w : Record → ℝ) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (dist : ι → D) (i j : ι) :
    sourcePartyScore w maintained sufficient usesToRealize dist i j =
      sourcePartyScore w maintained sufficient usesToRealize dist j i :=
  atomTable_symm w (partyMark (sourceKeeps maintained sufficient usesToRealize dist)) i j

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

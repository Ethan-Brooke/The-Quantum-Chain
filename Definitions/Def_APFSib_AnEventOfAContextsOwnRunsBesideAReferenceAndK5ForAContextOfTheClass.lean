/-
name: APFSib_AnEventOfAContextsOwnRunsBesideAReferenceAndK5ForAContextOfTheClass
title: An event of a contexts own runs beside a reference and K5 for a context of the class
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Beside, returned, act, asks, asPrep, K5. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatItIsForAContextToHaveTwoContextsAsItsMembersAndTheTwoSideBySide
import Theorems.Thm_APFSib_Any_two_contexts_are_members_of_some_context_and_if_both_have_the_common_knock_and_are_one_piece_so_is_every_context_that_has_them_as_members

set_option autoImplicit false

namespace APFSib.ItsOwnStates

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled the_two_members_compose shares_of_each_multiply

open APFSib.EveryContext APFSib.AnyContext

open APFSib.DrawnOccupant (DataRun Settled' data testsOf they_test MarksAll settled_by_the_readings)

open APFSib.StandsFor (Own nothing words one_matrix own_of own_family words_there nothing_num sum_times one_effect effect_herm rests_goes_with_effects)

open scoped ComplexOrder

open APFSib.Lines (pairs_settle runNum_seconds runNum_firsts)

variable {k n : ℕ} {F : Context n} {eps : ℝ}

/-- the event `Z` is the event `E` done at the second member, run for run -/
def Beside {C : Context (k * n)} (E : List (List (Own F))) (Z : List (List (Own C))) : Prop := List.Forall₂ (List.Forall₂ AtSecond) E Z

/-- what an event returns on one family, as a share of what `N` references of `L` times nothing return -/
noncomputable def returned (eps : ℝ) (T : Tests' F) (N L : ℕ) (E : List (List (Own F))) (P : List (Seen F)) : ℝ :=
  (E.map fun S => own eps T S P).sum / (N * own eps T (List.replicate L nothing) P)

/-- what an event does to a member's matrices, and what it asks -/
noncomputable def act (N L : ℕ) (E : List (List (Own F))) : Maps n := actOf N L (E.map words)

noncomputable def asks (N L : ℕ) (E : List (List (Own F))) : Matrix (Fin n) (Fin n) ℂ := backOf N L (E.map words)

/-- a family that does not come to nought, as a preparation of the tree's -/
def asPrep (P : List (Seen F)) (h : number P ≠ 0) : Prep n := ⟨P.map Seen.reads, h⟩

/-- **K5 for a context of the class,** for one event of its own runs and its reference -/
structure K5 (F : Context n) (eps : ℝ) (T : Tests' F) (N L : ℕ) (E : List (List (Own F))) : Prop where
  /-- it stands beside a reference of any size -/
  beside_any : ∀ {k : ℕ} (R : Context k), ∃ C : Context (k * n), Both R F C
  /-- and wherever it does, the event can be done there, the two members' runs go in either order, and a pair of states that they can test is a state that the pair can test -/
  stands : ∀ {k : ℕ} (R : Context k) (C : Context (k * n)), Both R F C → (∃ Z : List (List (Own C)), Beside E Z) ∧
    (∀ (u : Own R) (v : Own F) (Uo V : Own C), AtFirst u Uo → AtSecond v V → ∀ z : C.X, C.reads (C.run Uo.steps (C.run V.steps z)) = C.reads (C.run V.steps (C.run Uo.steps z))) ∧
    (InClass R → ∀ (x : Seen R) (y : Seen F) (z : C.X), C.reads z = across x.reads y.reads → Tested C z)
  /-- one family that the pair can test, beside a reference as large as the member, tells whether any map keeps what is positive positive beside every reference -/
  one_family_tells : ∀ (R : Context n) (C : Context (n * n)), InClass R → Both R F C → ∃ (D : List (Seen C)) (h : number D ≠ 0), ∀ Φ : Maps n, (withReference n Φ (density (asPrep D h))).PosSemidef ↔ CompletelyPositive Φ
  /-- done beside a reference, the event does what it does alone, with the reference let be, and that settles it -/
  let_be : ∀ {k : ℕ} (C : Context (k * n)) (Z : List (List (Own C))), Beside E Z → act N L Z = withReference k (act N L E) ∧
    (∀ (X : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ), act N L Z (inFirst n X * inSecond k Y) = inFirst n X * inSecond k (act N L E Y)) ∧
    (∀ Ψ : Maps (k * n), (∀ X Y, Ψ (inFirst n X * inSecond k Y) = inFirst n X * inSecond k (act N L E Y)) → Ψ = act N L Z) ∧
    (asks N L E = 1 → ∀ (Q : Matrix (Fin (k * n)) (Fin (k * n)) ℂ) (X : Matrix (Fin k) (Fin k) ℂ), (act N L Z Q * inFirst n X).trace = (Q * inFirst n X).trace)
  /-- it keeps what is positive positive beside every reference -/
  positive : (∀ {k : ℕ} (C : Context (k * n)) (Z : List (List (Own C))), Beside E Z → ∀ Q : Matrix (Fin (k * n)) (Fin (k * n)) ℂ, Q.PosSemidef → (act N L Z Q).PosSemidef) ∧ IsSumOfConjugations (act N L E)
  /-- what it returns is a trace -/
  returned_is : ∀ (P : List (Seen F)) (h : number P ≠ 0), returned eps T N L E P = ((act N L E (density (asPrep P h))).trace).re
  /-- where it returns no more than the reference on every family that the member can test, it raises no trace, and returns no more beside any reference -/
  no_more : (∀ P : List (Seen F), number P ≠ 0 → returned eps T N L E P ≤ 1) → (∀ Q : Matrix (Fin n) (Fin n) ℂ, Q.PosSemidef → ((act N L E Q).trace).re ≤ Q.trace.re) ∧
    ∀ {k : ℕ} (C : Context (k * n)) (T' : Tests' C) (Z : List (List (Own C))), Beside E Z → ∀ P : List (Seen C), number P ≠ 0 → returned eps T' N L Z P ≤ 1
  /-- it returns the whole on every such family exactly when it keeps every trace, and then it does so beside any reference -/
  the_whole : ((∀ P : List (Seen F), number P ≠ 0 → returned eps T N L E P = 1) ↔ ∀ Q : Matrix (Fin n) (Fin n) ℂ, (act N L E Q).trace = Q.trace) ∧
    ((∀ P : List (Seen F), number P ≠ 0 → returned eps T N L E P = 1) → ∀ {k : ℕ} (C : Context (k * n)) (T' : Tests' C) (Z : List (List (Own C))), Beside E Z → ∀ P : List (Seen C), number P ≠ 0 → returned eps T' N L Z P = 1)

end APFSib.ItsOwnStates

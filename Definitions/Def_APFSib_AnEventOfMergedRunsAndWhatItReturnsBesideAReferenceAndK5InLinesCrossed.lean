/-
name: APFSib_AnEventOfMergedRunsAndWhatItReturnsBesideAReferenceAndK5InLinesCrossed
title: An event of merged runs and what it returns beside a reference and K5 in lines crossed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Ev, Beside, own, returned, act, asks, K5. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ARunAtTheFirstMemberAndAtTheSecondAndK4InLinesCrossed
import Theorems.Thm_APFSib_K4_holds_in_lines_crossed_where_each_members_own_runs_are_there_go_in_either_order_leave_the_other_members_answers_alone_and_merged_are_all_the_context_does

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant APFSib.DrawnOccupant

open scoped ComplexOrder

variable {k n : ℕ} {eps : ℝ}

/-- an event: branches kept apart, each of them runs merged -/
abbrev Ev (n : ℕ) : Type := List (List (DataRun n))

/-- the event `Z` on the context is the event `E` done at the second member, the first let be -/
def Beside (E : Ev n) (Z : Ev (k * n)) : Prop := List.Forall₂ (List.Forall₂ AtSecond) E Z

/-- what a branch returns: the family it makes, tested by itself -/
noncomputable def own (eps : ℝ) (T : Outs n → DataRun n) (S : List (DataRun n)) (P : Fam n) : ℝ := score eps T (after S P) S P

/-- **what an event returns,** as a share of what `N` references of `L` times nothing return -/
noncomputable def returned (eps : ℝ) (T : Outs n → DataRun n) (N L : ℕ) (E : Ev n) (P : Fam n) : ℝ :=
  (E.map fun S => own eps T S P).sum / (N * own eps T (List.replicate L nothing) P)

/-- **what an event does** to a member's matrices, and what it asks -/
noncomputable def act (N L : ℕ) (E : Ev n) : Maps n := ((1 / ((N : ℝ) * (L : ℝ) ^ 2) : ℝ) : ℂ) • (E.map fun S => conjBy (num S)).sum

noncomputable def asks (N L : ℕ) (E : Ev n) : Matrix (Fin n) (Fin n) ℂ := ((1 / ((N : ℝ) * (L : ℝ) ^ 2) : ℝ) : ℂ) • (E.map fun S => (num S)ᴴ * num S).sum

/-- **K5, in lines crossed,** for one event and its reference -/
structure K5 (n : ℕ) (eps : ℝ) (T : ∀ g : ℕ, Outs g → DataRun g) (N L : ℕ) (E : Ev n) : Prop where
  /-- a member stands beside a reference of any size, every pair is made by the two members' own runs, and those go in either order -/
  beside_any : ∀ k : ℕ, (∃ z₀ : Settled' (k * n), ∀ (x : Settled' k) (y : Settled' n), ∃ (u : DataRun k) (v : DataRun n) (Uo V : DataRun (k * n)), AtFirst u Uo ∧ AtSecond v V ∧ Pair x y (crossed Uo.lines (crossed V.lines z₀))) ∧
    (∃ Z : Ev (k * n), Beside E Z) ∧
    ∀ (u : DataRun k) (v : DataRun n) (Uo V : DataRun (k * n)), AtFirst u Uo → AtSecond v V → ∀ z : Settled' (k * n), data (crossed Uo.lines (crossed V.lines z)) = data (crossed V.lines (crossed Uo.lines z))
  /-- one family, beside a reference as large as the member, tells whether any map keeps what is positive positive beside every reference -/
  one_family_tells : ∃ (D : Fam (n * n)) (h : number D ≠ 0), ∀ Φ : Maps n, (withReference n Φ (density (asPrep D h))).PosSemidef ↔ CompletelyPositive Φ
  /-- done beside a reference, the event does what it does alone, with the reference let be, and that settles it -/
  let_be : ∀ (k : ℕ) (Z : Ev (k * n)), Beside E Z → act N L Z = withReference k (act N L E) ∧
    (∀ (X : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ), act N L Z (inFirst n X * inSecond k Y) = inFirst n X * inSecond k (act N L E Y)) ∧
    (∀ Ψ : Maps (k * n), (∀ X Y, Ψ (inFirst n X * inSecond k Y) = inFirst n X * inSecond k (act N L E Y)) → Ψ = act N L Z) ∧
    (asks N L E = 1 → ∀ (R : Matrix (Fin (k * n)) (Fin (k * n)) ℂ) (X : Matrix (Fin k) (Fin k) ℂ), (act N L Z R * inFirst n X).trace = (R * inFirst n X).trace)
  /-- every run of it, with any run after, is a trial that goes by any rule, with a bill of `ε` for each output drawn, and never more than the whole -/
  bills : ∀ (k : ℕ) (Z : Ev (k * n)), Beside E Z → ∀ S ∈ Z, ∀ s ∈ S, ∀ (w : DataRun (k * n)) (z : Settled' (k * n)), (∀ ρ : Rule (k * n), ∃ t, Goes ρ (trial [s, w] z) (z, ∅) t) ∧
    billOf eps (trial [s, w] z) = eps * (marks (crossed w.lines (crossed s.lines z))).card ∧ ∀ w', billOf eps (trial [s, w] z ++ w') ≤ eps * (2 * (k * n : ℕ))
  /-- it keeps what is positive positive beside every reference -/
  positive : (∀ (k : ℕ) (Z : Ev (k * n)), Beside E Z → ∀ R : Matrix (Fin (k * n)) (Fin (k * n)) ℂ, R.PosSemidef → (act N L Z R).PosSemidef) ∧ IsSumOfConjugations (act N L E)
  /-- what it returns is a trace -/
  returned_is : ∀ (P : Fam n) (h : number P ≠ 0), returned eps (T n) N L E P = ((act N L E (density (asPrep P h))).trace).re
  /-- where it returns no more than the reference on every family, it raises no trace, and returns no more beside any reference -/
  no_more : (∀ P : Fam n, number P ≠ 0 → returned eps (T n) N L E P ≤ 1) → (∀ R : Matrix (Fin n) (Fin n) ℂ, R.PosSemidef → ((act N L E R).trace).re ≤ R.trace.re) ∧
    ∀ (k : ℕ) (Z : Ev (k * n)), Beside E Z → ∀ P : Fam (k * n), number P ≠ 0 → returned eps (T (k * n)) N L Z P ≤ 1
  /-- it returns the whole on every family exactly when it keeps every trace, and then it does so beside any reference -/
  the_whole : ((∀ P : Fam n, number P ≠ 0 → returned eps (T n) N L E P = 1) ↔ ∀ R : Matrix (Fin n) (Fin n) ℂ, (act N L E R).trace = R.trace) ∧
    ((∀ P : Fam n, number P ≠ 0 → returned eps (T n) N L E P = 1) → ∀ (k : ℕ) (Z : Ev (k * n)), Beside E Z → ∀ P : Fam (k * n), number P ≠ 0 → returned eps (T (k * n)) N L Z P = 1)

end APFSib.Lines

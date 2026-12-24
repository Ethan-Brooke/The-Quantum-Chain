/-
name: APFSib_FormalSumsOfRunsWhatIsLostOfThemAndK2InLinesCrossed
title: Formal sums of runs what is lost of them and K2 in lines crossed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: (an instance), doesHom, reading, formal, null, paidOne, shareOne, effect, asPrep, K2, crossing, up, down. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_on_every_occupant_of_B06_in_held_rings_K1s_classes_are_the_original_objects_and_each_score_is_the_bill_of_a_protocol_that_draws_what_two_objects_have_alike
import Definitions.Def_APFSib_TheOutputsTwoSettledFormsHaveAlikeAndK1InLinesCrossed
import Definitions.Def_APFSib_TrialsMadeOfWholeRunsAndDrawingsAndARuleOfTheBookAskedOnceForEach
import Theorems.Thm_APFSib_K1_holds_in_lines_crossed_on_the_occupant_drawn_in_marks_where_two_settled_forms_are_compared_by_a_bill_less_half_of_the_full_one
import Theorems.Thm_APFSib_By_any_rule_that_puts_nothing_on_an_empty_book_runs_and_then_drawing_what_stands_marked_goes_and_is_billed_a_price_for_each_mark_once

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K5OnTheOccupant APFSib.DrawnOccupant APFBuilder.K1Families APFBuilder.K1Bound

open scoped ComplexOrder

variable {n : ℕ} {eps : ℝ} {T : Outs n → DataRun n}

/-- runs one after another: `u * v` is `v` first, then `u` -/
instance : Monoid (DataRun n) where
  one := nothing
  mul u v := v.andThen u
  one_mul u := run_ext (List.append_nil _)
  mul_one u := run_ext (List.nil_append _)
  mul_assoc u v w := run_ext (List.append_assoc _ _ _).symm

/-- what a run does, as a map that takes one after another to the product -/
noncomputable def doesHom (n : ℕ) : DataRun n →* Matrix (Fin n) (Fin n) ℂ where
  toFun := does
  map_one' := (does_eq _).trans mat_nothing.1
  map_mul' u v := does_andThen v u

/-- **formal sums of runs,** read as matrices -/
noncomputable def reading (n : ℕ) : MonoidAlgebra ℝ (DataRun n) →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  MonoidAlgebra.lift ℝ (Matrix (Fin n) (Fin n) ℂ) (DataRun n) (doesHom n)

/-- runs merged, as a formal sum -/
noncomputable def formal (S : List (DataRun n)) : MonoidAlgebra ℝ (DataRun n) := (S.map (MonoidAlgebra.of ℝ (DataRun n))).sum

/-- the formal sums made of runs merged that nothing tells apart, one less the other -/
noncomputable def null (eps : ℝ) (T : Outs n → DataRun n) : Submodule ℝ (MonoidAlgebra ℝ (DataRun n)) :=
  Submodule.span ℝ {X | ∃ S S', Same eps T S S' ∧ X = formal S - formal S'}

/-- what is paid when a family is prepared, asked by `S` beside `L` times nothing, and tested by itself; and its share of the full payment -/
noncomputable def paidOne (eps : ℝ) (T : Outs n → DataRun n) (L : ℕ) (P : Fam n) (S : List (DataRun n)) : ℝ := score eps T P (List.replicate L nothing ++ S) P

noncomputable def shareOne (eps : ℝ) (T : Outs n → DataRun n) (L : ℕ) (P : Fam n) (S : List (DataRun n)) : ℝ :=
  paidOne eps T L P S / paidOne eps T L P (List.replicate L nothing)

/-- the effect that a question is -/
noncomputable def effect (L : ℕ) (S : List (DataRun n)) : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℝ) • 1 + (1 / (4 * (L : ℝ))) • (num S + (num S)ᴴ)

/-- a family whose number is not nought, as a preparation -/
def asPrep (P : Fam n) (h : number P ≠ 0) : Prep n := ⟨P.map data, h⟩

/-- **K2, in lines crossed.** `C` is the room there is. -/
structure K2 (eps C : ℝ) (T : Outs n → DataRun n) : Prop where
  /-- what all the questions tell of a family is its net counts, and its number says the same -/
  told : ∀ P P' : Fam n, (∀ (E : Fam n) (S : List (DataRun n)), score eps T E S P = score eps T E S P') ↔ ∀ i, count P i = count P' i
  number_tells : ∀ P P' : Fam n, number P = number P' ↔ ∀ i, count P i = count P' i
  /-- numbers add, crossing acts on them by its matrix, and every score is read off them -/
  number_adds : ∀ P Q : Fam n, number (P ++ Q) = number P + number Q
  number_goes : ∀ (S : List (DataRun n)) (P : Fam n), number (after S P) = num S *ᵥ number P
  scored : ∀ (E : Fam n) (S : List (DataRun n)) (P : Fam n), score eps T E S P = eps * twoEnded (number P) (number E) (num S)
  /-- by one form and no other -/
  one_form : ∀ β : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ,
    (∀ (E P : Fam n) (S : List (DataRun n)), β (number P) (number E) (num S) = score eps T E S P / eps) → ∀ x y M, β x y M = twoEnded x y M
  /-- two families score alike when each is tested by itself exactly when one common turn takes the one number to the other -/
  one_turn_unseen : ∀ P P' : Fam n, (∀ S : List (DataRun n), score eps T P S P = score eps T P' S P') ↔ ∃ u : ℂ, u * star u = 1 ∧ ∀ i, number P' i = u * number P i
  /-- families come as near as asked to any numbers -/
  numbers_near : ∀ (x : Fin n → ℂ) (d : ℝ), 0 < d → ∃ (P : Fam n) (L : ℕ), 1 ≤ L ∧ ∀ r, dist ((L : ℝ)⁻¹ • number P r) (x r) < d
  /-- any reading is reached from any other by a run -/
  reached : ∀ x y : Settled' n, ∃ u : DataRun n, data (crossed u.lines x) = data y
  /-- runs merged that nothing tells apart are those with one matrix. One form tested by one form tells, and so do the net counts after -/
  same_is : ∀ S S' : List (DataRun n), Same eps T S S' ↔ num S = num S'
  same_singly : ∀ S S' : List (DataRun n), Same eps T S S' ↔ ∀ e x : Settled' n, score eps T [e] S [x] = score eps T [e] S' [x]
  same_by_counts : ∀ S S' : List (DataRun n), Same eps T S S' ↔ ∀ (P : Fam n) (i : Rd n), count (after S P) i = count (after S' P) i
  /-- and that goes on being so whatever is done before or after, or merged with them -/
  same_goes_on : ∀ S S' : List (DataRun n), Same eps T S S' → (∀ V Uo, Same eps T (through V S Uo) (through V S' Uo)) ∧ ∀ R R', Same eps T R R' → Same eps T (S ++ R) (S' ++ R')
  /-- the formal sums of runs map onto every complex matrix, and lose exactly the sums that nothing tells from nought -/
  every_matrix : Function.Surjective (reading n) ∧ ∀ X, reading n X = 0 ↔ X ∈ null eps T
  /-- the run that goes back brings back every mark of the form, and is the adjoint -/
  going_back : ∀ u : DataRun n, ∃ v : DataRun n, (∀ x : Settled' n, crossed v.lines (crossed u.lines x) = x ∧ crossed u.lines (crossed v.lines x) = x) ∧ does v = (does u)ᴴ
  /-- questions and families that nothing tells apart have one share and one effect -/
  share_is_settled : ∀ (L : ℕ) (S S' : List (DataRun n)), Same eps T S S' → ∀ P P' : Fam n, (∀ i, count P i = count P' i) → shareOne eps T L P S = shareOne eps T L P' S' ∧ effect L S = effect L S'
  /-- a share is a state read on an effect, and shares lie from nought to one exactly when the effect does -/
  share_is : ∀ L : ℕ, 1 ≤ L → ∀ S : List (DataRun n), (∀ (P : Fam n) (h : number P ≠ 0), shareOne eps T L P S = stateOf (asPrep P h) (effect L S)) ∧
    ((∀ P : Fam n, number P ≠ 0 → 0 ≤ shareOne eps T L P S ∧ shareOne eps T L P S ≤ 1) ↔ (effect L S).PosSemidef ∧ (1 - effect L S).PosSemidef) ∧
    ((∃ S', Same eps T S S' ∧ S'.length ≤ L) → (effect L S).PosSemidef ∧ (1 - effect L S).PosSemidef)
  /-- a share is a share of whole bills of trials: do each run, do the test, draw what stands marked. Each goes by any rule, and there is room for it and for what follows -/
  share_is_of_bills : ∀ S : List (DataRun n), S ≠ [] → ∀ x : Settled' n,
    shareOne eps T S.length [x] S = (S.map fun u => billOf eps (trial [u, T (data x)] x)).sum / (S.length * (eps * (2 * n))) ∧
      ∀ u ∈ S, (∀ ρ : Rule n, ∃ t, Goes ρ (trial [u, T (data x)] x) (x, ∅) t) ∧ ∀ w, billOf eps (trial [u, T (data x)] x ++ w) ≤ C
  /-- a trial goes from every form exactly when it draws nothing, by any rule -/
  draws_nothing : ∀ (ρ : Rule n) (w : List (Act n)), (∀ x : Settled' n, ∃ t, Goes ρ w (x, ∅) t) ↔ drawnIn w = ∅
  /-- two runs are scored alike, one form tested by one form, exactly when the same acts can follow them, by any one rule. And then they leave one form, mark for mark -/
  one_future : ∀ (ρ : Rule n) (u v : DataRun n), ((∀ e x : Settled' n, score eps T [e] [u] [x] = score eps T [e] [v] [x]) ↔
      ∀ (w : List (Act n)) (x : Settled' n), (∃ t, Goes ρ (.cross u :: w) (x, ∅) t) ↔ ∃ t, Goes ρ (.cross v :: w) (x, ∅) t) ∧
    ((∀ e x : Settled' n, score eps T [e] [u] [x] = score eps T [e] [v] [x]) → ∀ x : Settled' n, crossed u.lines x = crossed v.lines x)
  /-- the effects of single runs span every self-adjoint matrix -/
  effects_span : ∀ A : Matrix (Fin n) (Fin n) ℂ, Aᴴ = A → A ∈ Submodule.span ℝ (Set.range fun u : DataRun n => effect 1 [u])
  /-- nothing crossed is the sure effect, and the only one -/
  sure : (∀ L : ℕ, 1 ≤ L → effect L (List.replicate L (nothing : DataRun n)) = 1 ∧ ∀ P : Fam n, number P ≠ 0 → shareOne eps T L P (List.replicate L nothing) = 1) ∧
    ∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ (P : Fam n) (h : number P ≠ 0), stateOf (asPrep P h) E = 1) → E = 1
  /-- what every family reads from nought to one lies from nought to one -/
  order : ∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ (P : Fam n) (h : number P ≠ 0), 0 ≤ stateOf (asPrep P h) E ∧ stateOf (asPrep P h) E ≤ 1) → E.PosSemidef ∧ (1 - E).PosSemidef
  /-- families kept apart, taken together, are a density -/
  kept_apart : ∀ L : List (Prep n), L ≠ [] → stateOfMany L 1 = 1 ∧ (∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → 0 ≤ stateOfMany L A) ∧ (densityOfMany L).PosSemidef ∧
    (densityOfMany L).trace = 1 ∧ ∀ X : Matrix (Fin n) (Fin n) ℂ, stateOfMany L X = ((densityOfMany L * X).trace).re

/-- a run of crossings for each run of ring moves, the same one each time -/
noncomputable def crossing (w : List (RMove n)) : DataRun n := (every_run_is_crossed w).choose

/-- formal sums of runs of ring moves, taken to formal sums of runs of crossings, and the other way -/
noncomputable def up (n : ℕ) : Formal n →ₗ[ℝ] MonoidAlgebra ℝ (DataRun n) := MonoidAlgebra.mapDomainLinearMap ℝ ℝ fun w => crossing (FreeMonoid.toList w)

noncomputable def down (n : ℕ) : MonoidAlgebra ℝ (DataRun n) →ₗ[ℝ] Formal n := MonoidAlgebra.mapDomainLinearMap ℝ ℝ fun u => FreeMonoid.ofList u.word

end APFSib.Lines

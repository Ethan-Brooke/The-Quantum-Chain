/-
name: APFAuditor_on_the_rebuilt_occupants_own_whole_drawing_B06s_drawing_K1s_typed_form_its_table_and_its_additivity_hold_together_at_k_one_and_a_bill_of_two_n_epsilon
title: On the rebuilt occupant's own whole drawing, B06's drawing, K1's typed form, its table and its additivity hold together, at k one and a bill of two n epsilon
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (277), Closet branch auditor/277-e05447d4, 22 December 2026, on Sib 659 and MSG builder 610; research, carried under
 record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Take the rebuilt occupant (row 4031) with n rings read against one more, n at least one, a positive tariff, and the capacity as
    given. One and the same whole drawing, at its own seat, draws exactly the family that the occupant carries. It keeps 2 n records
    and costs 2 n epsilon, inside the capacity. So the k of row 4025 is one.
 2. On those same records K1's typed form holds at scale epsilon. The space comes from the table on both sides, and the score adds over
    families of full readings (row 4043).
 3. For more than one ring, the coordinate of one ring at the empty word is no full reading. It is half the sum of two: the reading all
    positive, and the one with every other ring turned over. So the average of four scores is epsilon times the score of the words.
 4. Each full reading is the end of a separate run that starts and ends with an empty book, draws nothing and costs nothing.
note: Said of the family built at rows 4028 to 4031. Items 3 and 4 are recovery by calculation from separate runs. They supply no averaging in one trial, no free reading, and no right to run those holds against a filled book. Not said of the original receiver, or of every occupant of B06. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheReadingWithEveryOtherRingTurnedOverTheOutputOfAWordAndTheListedReadingOfAState
import Theorems.Thm_APFBuilder_the_rebuilt_occupant_meets_B06s_nine_sentences_holds_every_distinction_of_its_context_and_has_K1s_typed_form_on_its_own_records_at_a_whole_bill_of_two_n_k_epsilon
import Theorems.Thm_APFSib_from_a_table_that_meets_K1s_typed_hypotheses_the_score_adds_over_families_drawn_side_by_side_and_the_space_and_its_pairing_are_built_from_the_table_alone
import Definitions.Def_APFBuilder_TheRebuiltOccupantItsListItsTasksItsRecordsItsSeatAndWhatItCarries
import Definitions.Def_APFSib_TheTableOfCompletedScoresItsTwoReadingsAndTheNumberOfAFamilyOfReadings

set_option autoImplicit false

namespace APFAuditor.Table277

open APFPaper5.K1 APFSib.K1OnRecords APFSib.K1OnNRings APFOccupant.AnyRings

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.K1Finish APFBuilder.K1OnHeldRings

open APFSib.MobiusOccupant.ContextHoldReach Matrix

variable {n : ℕ}

theorem notOneReading (r j : Fin n) (d : j ≠ r) (o : Outs n) :
    phases o ≠ runClass r [] := by
  intro eq
  have e := congrFun eq j
  simp only [phases, runClass, ract, one_mulVec, Pi.single_eq_of_ne d] at e
  cases a : o (j,false) <;> cases b : o (j,true) <;> simp [a,b,ph,Complex.I_ne_zero] at e

theorem twoInputs (r : Fin n) :
    phases (fun _ => false) + phases (opposed r) =
    (Pi.single r (1 : ℂ) : Fin n → ℂ) + Pi.single r (1 : ℂ) := by
  funext j
  by_cases h : j = r
  · subst j
    simp [phases, opposed, ph]
  · simp [phases, opposed, ph, h]

theorem twoOutputs (r : Fin n) (w : List (RMove n)) :
    output w (fun _ => false) + output w (opposed r) = runClass r w + runClass r w := by
  unfold output runClass
  rw [← Matrix.mulVec_add, twoInputs, Matrix.mulVec_add]

theorem fourScores {F : (Fin n → ℂ) → (Fin n → ℂ) → ℝ} {c : ℝ} (h : MeetsK1 F c)
    (r : Fin n) (v w : List (RMove n)) :
    F (output v (fun _ => false)) (output w (fun _ => false)) +
    F (output v (fun _ => false)) (output w (opposed r)) +
    (F (output v (opposed r)) (output w (fun _ => false)) +
    F (output v (opposed r)) (output w (opposed r))) = 4 * (c * wordScore r v w) := by
  obtain ⟨_, bil, _, _, rep, _⟩ := h
  have e := rep r v w
  rw [← bil.2.2.1, ← bil.2.2.1, ← bil.1, twoOutputs, twoOutputs, bil.1, bil.2.2.1, e]
  ring

open APFPaper1.Continuation APFPaper1.Source APFB06 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

/-- Each full vector is the end of a separate execution, starting with an empty book.
The claim is about the values of the listed tests, without drawing any of them. -/
theorem realized (w : List (RMove n)) (o : Outs n) :
    ∃ (x y : StM m n) (W : Word Fr n n),
      reading m eps C hC x = o ∧ x.2 = ∅ ∧ Executes (stepM m) W x y ∧ drawn W = ∅ ∧
      calibration eps n (resource n ⟨n, W⟩) = 0 ∧ y.2 = ∅ ∧
      phases (reading m eps C hC y) = output w o := by
  obtain ⟨a, _, ha⟩ := every_combination m n o
  let x : StM m n := (a, ∅)
  obtain ⟨W, y, hw, hd, hc, hy, he⟩ :=
    every_run_is_run_by_holds_and_read_at_its_end eps C hC n w (seen m x) rfl
  obtain ⟨z, hz, e⟩ := a_run_seen_is_the_sight_of_a_run m W x y hw
  subst y
  refine ⟨x, z, W, ha, rfl, hz, hd, hc, hy, ?_⟩
  change phases (reading m eps C hC z) = ract w *ᵥ phases (readAgainst (m.outs n a)) at he
  rw [ha] at he
  exact he

open APFSib.K1FromTheTable APFSib.K1sTableOfOwnRecords APFSib.K1OnRecordsOfTallies

/-- A single application to the record form of the rebuilt occupant's own whole drawing. -/
theorem joined (heps : 0 < eps) (hn : 1 ≤ n) (r : Fin n) :
    CtM m eps C n (seatM m n) (whole n).val ∧
    DrawsExactly (kept n) (sufficientM m eps C hC n) (usesM m eps C hC n) (fun _ => True) (whole n)
      (occupantM m eps C hC n).carried ∧
    (resource n (whole n).val).card = 2 * n ∧
    calibration eps n (resource n (whole n).val) = eps * (2 * n : ℕ) ∧
    calibration eps n (resource n (whole n).val) ≤ C n ∧
    let K := keptByFragments (Rec := Rec) keptFrag n (whole n).val.2
    let F := recordForm (fun _ : ↥K => (eps : ℝ)) (partyMark (outKeeps (kept n) (sufficientM m eps C hC n)
          (usesM m eps C hC n) (tkM m eps C hC n) K))
    MeetsK1 F (eps : ℝ) ∧
    (∃ (eP : ((List (RMove n) →₀ ℝ) ⧸ LinearMap.ker (byTests (eps : ℝ) r)) ≃ₗ[ℝ] (Fin n → ℂ))
      (eE : ((List (RMove n) →₀ ℝ) ⧸ LinearMap.ker (byPreparations (eps : ℝ) r)) ≃ₗ[ℝ] (Fin n → ℂ)),
      ∀ v w, F (eE (Submodule.Quotient.mk (Finsupp.single v 1))) (eP (Submodule.Quotient.mk (Finsupp.single w 1))) =
        table (eps : ℝ) r v w) ∧
    (∀ (f f' : List (Outs n)) z, F z (famNum (f ++ f')) = F z (famNum f) + F z (famNum f') ∧
      F (famNum (f ++ f')) z = F (famNum f) z + F (famNum f') z) := by
  have card : (resource n (whole n).val).card = 2 * n := by
    unfold resource
    rw [kept_is_drawn, Finset.card_image_of_injective _ recOf_injective]
    change (drawn (drawAll _)).card = _
    rw [drawn_drawAll, Finset.toList_toFinset, Finset.card_univ]
    simp [mul_comm]
  obtain ⟨_, k, _, hcount, _, _, h⟩ := K1s_form_and_the_exact_bill m eps C hC heps n hn
  change (resource n (whole n).val).card = 2 * n * k at hcount
  rw [card] at hcount
  have hk : k = 1 := Nat.eq_of_mul_eq_mul_left (show 0 < 2 * n by omega)
    (by rw [← hcount, mul_one])
  subst k
  simp only [Nat.cast_one, mul_one] at h
  have bill := the_whole_reading_costs_two_epsilon_a_ring eps n
  have hp : 0 < (eps : ℝ) := by exact_mod_cast heps
  exact ⟨the_whole_reading_follows m eps C hC n, the_rebuilt_occupant_draws_its_family m eps C hC n,
    card, bill, bill.symm ▸ hC n, h, (the_ordered_score_from_the_table hp h r).2.1,
    the_table_adds_over_families_of_readings h⟩

end APFAuditor.Table277

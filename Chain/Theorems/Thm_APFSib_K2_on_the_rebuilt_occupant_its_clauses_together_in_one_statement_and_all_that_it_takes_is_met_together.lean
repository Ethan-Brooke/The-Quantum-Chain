/-
name: APFSib_K2_on_the_rebuilt_occupant_its_clauses_together_in_one_statement_and_all_that_it_takes_is_met_together
title: K2 on the rebuilt occupant: its clauses together in one statement, and all that it takes is met together
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet f32bce58c, 22 December 2026, on the author's words to her: 09:20 "Let's move on to k2 - what is required to discharge k2" and 09:24
 "Yes, we should be able to prove that, proceed and try to close all of it"; research, not reviewed by the Auditor, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. For held rings made of anything, two or more read against ring 0, a least cost above nought, and any choice of a test for each reading: which
    closed experiments count, completed scores, strong congruence, completed-record totality, linear score separation, the full involutive
    readout quotient, the certain effect, physical realization, order soundness, and positive states, in one statement.
 2. All that it takes can be met together.
note: Sib: research, not reviewed by the Auditor. Only the rebuilt occupant. It stands on K1's merged score, and so on record 252. K2 is not marked discharged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_the_certain_effect_what_is_returned_the_order_from_families_of_preparations_and_each_states_one_density
import Definitions.Def_APFSib_TheEffectOfARunWhatIsReturnedTheStateOfAFamilyOfPreparationsAndItsDensity

set_option autoImplicit false

namespace APFSib.K2OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open scoped ComplexOrder

variable {n : ℕ} (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hC in
/-- **K2's clauses, together, on the rebuilt occupant.** Held rings made of anything, two or more read against ring 0;
`e` the least cost; any choice of a test for each reading. -/
theorem K2_on_the_rebuilt_occupant (he : 0 < e) (hn : 2 ≤ n) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) :
    -- the closed-boundary architecture: what can follow every preparation keeps no record; and what also respects merging is a run
    (∀ W : Word Fr n n, ((∀ x : StM m n, x.2 = ∅ → ∃ y, Executes (stepM m) W x y) ↔ resource n ⟨n, W⟩ = ∅) ∧
      (resource n ⟨n, W⟩ = ∅ → ∃ H : Hold (n + 1), (∀ x y : StM m n, Executes (stepM m) W x y → m.outs n y.1 = H.act (m.outs n x.1)) ∧
        (RespectsMerging H ↔ ∃ w : List (RMove n), ∀ x y : StM m n, Executes (stepM m) W x y →
          readAgainst (m.outs n y.1) = doneTo (holdsOf w) (readAgainst (m.outs n x.1))))) ∧
    -- each completed experiment is one run of the context, inside the capacity, and its score is its bill less half the whole bill
    (∀ (o : Outs n) (w : List (RMove n)) (x : StM m n), x.2 = ∅ →
      let l := holdsOf w ++ T o
      let S := marked (doneTo l (readAgainst (m.outs n x.1)))
      CtM m e C n x ⟨n, testWord l S⟩ ∧ runScore (e : ℝ) T [o] [w] [readAgainst (m.outs n x.1)] =
        (calibration e n (resource n ⟨n, testWord l S⟩) : ℝ) - (calibration e n (resource n (whole n).val) : ℝ) / 2) ∧
    -- strong contextual congruence
    (∀ S S' : List (List (RMove n)), StrongEq (e : ℝ) T S S' →
      (∀ V Un, StrongEq (e : ℝ) T (through V S Un) (through V S' Un)) ∧
        ∀ R R', StrongEq (e : ℝ) T R R' → StrongEq (e : ℝ) T (S ++ R) (S' ++ R')) ∧
    -- completed-record context totality, for runs and for families
    (∀ w w' : List (RMove n), (∀ o p, runScore (e : ℝ) T [o] [w] [p] = runScore (e : ℝ) T [o] [w'] [p]) ↔
      ∀ (v : Word Fr n n) (x : StM m n), x.2 = ∅ →
        ((∃ y, Executes (stepM m) (after (holdsOf w) v) x y) ↔ ∃ y, Executes (stepM m) (after (holdsOf w') v) x y)) ∧
    (∀ S S' : List (List (RMove n)), (∀ o p, runScore (e : ℝ) T [o] S [p] = runScore (e : ℝ) T [o] S' [p]) ↔
      ∀ P i, oriented (endsAfter S P) i = oriented (endsAfter S' P) i) ∧
    -- linear score separation
    (∀ X : Formal n, X ∈ nullCont (e : ℝ) T ↔ X ∈ nullScore (e : ℝ)) ∧
    -- the full involutive readout quotient
    (Function.Surjective (mat n) ∧ (∀ X, mat n X = 0 ↔ X ∈ nullCont (e : ℝ) T) ∧ (∀ X, mat n (walkBack n X).unop = (mat n X)ᴴ)) ∧
    -- the certain effect: the unit, the only such class, and a different process from the identity channel
    (effectOf [([] : List (RMove n))] = 1 ∧ (∀ P : Prep n, returned (e : ℝ) T P.1 [[]] = 1) ∧
      (∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ P : Prep n, stateOf P E = 1) → E = 1) ∧
      ∀ p : Outs n, testWord (T p) (marked (doneTo (T p) p)) ≠ Word.nil n) ∧
    -- physical realization: what is returned is the state's reading of the effect, a share of the bill for one of each
    ((∀ (P : Prep n) (S : List (List (RMove n))), S ≠ [] → returned (e : ℝ) T P.1 S = stateOf P (effectOf S)) ∧
      (∀ (w : List (RMove n)) (x : StM m n), x.2 = ∅ →
        let p := readAgainst (m.outs n x.1)
        let l := holdsOf w ++ T p
        returned (e : ℝ) T [p] [w] = (calibration e n (resource n ⟨n, testWord l (marked (doneTo l p))⟩) : ℝ) /
          (calibration e n (resource n (whole n).val) : ℝ)) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, Aᴴ = A → A ∈ Submodule.span ℝ (Set.range (effect (n := n)))) ∧
    -- order soundness
    ((∀ S : List (List (RMove n)), S ≠ [] → (effectOf S).PosSemidef ∧ (1 - effectOf S).PosSemidef) ∧
      ∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ P : Prep n, 0 ≤ stateOf P E ∧ stateOf P E ≤ 1) →
        E.PosSemidef ∧ (1 - E).PosSemidef) ∧
    -- every state extends to a positive unital one, by one density
    ∀ L : List (Prep n), L ≠ [] → stateOfMany L 1 = 1 ∧ (∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → 0 ≤ stateOfMany L A) ∧
      (densityOfMany L).PosSemidef ∧ (densityOfMany L).trace = 1 ∧ ∀ X, stateOfMany L X = (densityOfMany L * X).trace.re := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : 1 ≤ n := le_trans (by norm_num) hn
  refine ⟨fun W => ⟨(a_process_follows_every_preparation_exactly_when_it_keeps_no_record m W).1,
      the_closed_processes_of_merged_families_are_the_runs m hn W⟩,
    fun o w x hx => (each_closed_experiment_is_one_run m e C hC T hT o w x hx).2,
    strong_equivalence_is_a_congruence _ en T hT, completed_record_totality _ en T hT m,
    completed_record_totality_of_families _ en T hT, linear_score_separation _ en T hT,
    ⟨mat_onto, (the_closed_readout_quotient _ en T hT).2.1, the_adjoint_is_the_walk_back⟩,
    ⟨(the_certain_effect _ en T hT).1, (the_certain_effect _ en T hT).2.1, (the_certain_effect _ en T hT).2.2.1,
      fun p => (the_certain_effect_is_not_the_identity_channel T hT e h1 p).2.2.2.2⟩,
    ⟨fun P S hS => (what_is_returned_is_the_states_reading _ en T hT P S hS).1,
      fun w x hx => (what_one_preparation_returns_is_the_share_of_the_whole_bill T hT m e C hC he h1 w x hx).2,
      every_self_adjoint_class_is_run.1⟩,
    ⟨effectOf_is_between, order_soundness.1⟩, fun L hL => ?_⟩
  obtain ⟨a, b, c, d, f, _⟩ := every_state_extends_to_a_positive_one L hL
  exact ⟨a, b, c, d, f⟩

/-- **All that it takes can be met together:** plain rings, a least cost of one, just the capacity for a whole reading,
and one test for each reading. -/
theorem what_it_takes_is_met : ∃ (m : Made) (e : NNReal) (C : ℕ → NNReal) (T : Outs n → List (Hold n)),
    (∀ g, m.X g = Outs (g + 1)) ∧ 0 < e ∧ (∀ g, e * (2 * g : ℕ) ≤ C g) ∧ ∀ o, Tests (T o) o :=
  ⟨⟨fun g => Outs (g + 1), fun _ x => x, fun _ h x => h.act x, fun _ _ _ => rfl, fun _ o => ⟨o, rfl⟩⟩, 1,
    fun g => (2 * g : ℕ), fun o => [toSeat o], fun _ => rfl, one_pos, fun g => by simp, every_reading_has_a_test⟩

end APFSib.K2OnTheOccupant

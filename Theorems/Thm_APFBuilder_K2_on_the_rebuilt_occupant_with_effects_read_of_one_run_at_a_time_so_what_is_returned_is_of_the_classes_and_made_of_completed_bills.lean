/-
name: APFBuilder_K2_on_the_rebuilt_occupant_with_effects_read_of_one_run_at_a_time_so_what_is_returned_is_of_the_classes_and_made_of_completed_bills
title: K2 on the rebuilt occupant, with effects read of one run at a time, so what is returned is of the classes and made of completed bills
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 22 December 2026, on Auditor 281; the clauses that are not on readout are Sib's (row 4141); research,
 carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The score of a family is the sum of its members' scores, over the tests, the runs and the preparations.
 2. The ratio over a list's length is the mean of what its members return one by one. So it reads the list with a record kept of which run was
    done, and not the family merged with none. That is why the Auditor's two lists return one and two thirds.
 3. For one run, what is returned is read off the classes: strongly equivalent runs, and preparations with the same joint counts, return the same.
 4. For each run there is another with which it makes a whole: their effects add to the unit, and what they return adds to one.
 5. On a merged family of preparations, what one run returns is made of the bills of completed runs: from each member, the run, and the test for
    each member; and the same with nothing between. The two sums are over the same pairs, whatever run is asked about.
 6. K2's clauses together, as in row 4141, with the clauses on physical realization and on the order said of the effects of single runs. These
    effects give every self-adjoint class as real combinations. A merged family of runs has scores, and no effect is claimed for it.
note: It answers Auditor 281 by the second of her two routes. In 5 the bills are of separate trials, one for each pair; no one run pays them all, and none is claimed. Two or more rings read against ring 0. K2 is not marked discharged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheBillOfOneCompletedRunFromOneReadingThroughARunToTheTestOfAnother

set_option autoImplicit false

namespace APFBuilder.K2OneRun

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ} (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

include hT in
/-- The completed score of a family is the sum of its members': over the tests, the runs and the preparations. -/
theorem a_familys_score_is_its_members_sum (E : List (Outs n)) (S : List (List (RMove n))) (P : List (Outs n)) :
    runScore eps T E S P = (E.map fun e => (S.map fun w => (P.map fun p => runScore eps T [e] [w] [p]).sum).sum).sum := by
  have f1 : ∀ o : Outs n, famNum [o] = phases o := fun o => by simp [famNum]
  have r1 : ∀ w : List (RMove n), runNum [w] = ract w := fun w => by simp [runNum]
  have one : ∀ (e : Outs n) (w : List (RMove n)), (P.map fun p => runScore eps T [e] [w] [p]).sum = runScore eps T [e] [w] P := by
    intro e w
    simp only [runScore_eq eps T hT, f1]
    induction P with
    | nil => simp [famNum, twoEnded_zero_in]
    | cons p P ih =>
        rw [List.map_cons, List.sum_cons, ih, famNum_cons, twoEnded_add_in]; ring
  have two : ∀ e : Outs n, (S.map fun w => runScore eps T [e] [w] P).sum = runScore eps T [e] S P := by
    intro e
    simp only [runScore_eq eps T hT, r1]
    induction S with
    | nil => simp [runNum]
    | cons w S ih =>
        rw [List.map_cons, List.sum_cons, ih, show runNum (w :: S) = ract w + runNum S from rfl, map_add]; ring
  simp only [one, two]
  simp only [runScore_eq eps T hT, f1]
  induction E with
  | nil => simp [famNum, twoEnded_zero_out]
  | cons e E ih => rw [List.map_cons, List.sum_cons, ← ih, famNum_cons, twoEnded_add_out]; ring

include heps hT in
/-- **1. With a record kept of which run was done:** the number returned to a list of runs is the mean of the numbers returned
to its members, one by one. So it is a reading of the list with its records, and not of the family merged with none. -/
theorem the_ratio_is_the_mean_of_what_each_run_returns (P : Prep n) (S : List (List (RMove n))) (hS : S ≠ []) :
    returned eps T P.1 S = (1 / S.length : ℝ) * (S.map fun w => returned eps T P.1 [w]).sum := by
  have hl : (S.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.2 hS).ne'
  rw [(what_is_returned_is_the_states_reading eps heps T hT P S hS).1, effectOf_is_the_mean S hS, map_smul, map_list_sum,
    List.map_map, smul_eq_mul]
  congr 2
  refine List.map_congr_left fun w _ => ?_
  show stateOf P (effect w) = _
  rw [(what_is_returned_is_the_states_reading eps heps T hT P [w] (by simp)).1, effectOf_one]

include heps hT in
/-- **2. It descends, on both sides.** If two runs are strongly equivalent, whatever families stand before and after them, and two
families of preparations have the same joint counts, then the effects are one and the numbers returned are the same. The
reference is one thing throughout: the same preparations and tests with nothing done between. -/
theorem what_one_run_returns_is_read_off_the_classes (w w' : List (RMove n)) (h : StrongEq eps T [w] [w'])
    (P P' : List (Outs n)) (hP : ∀ i, oriented P i = oriented P' i) :
    effect w = effect w' ∧ returned eps T P [w] = returned eps T P' [w'] := by
  have k : ract w = ract w' := by
    have := (strongly_equivalent_exactly_when_scored_alike eps heps T hT _ _).2.1 h
    simpa [runNum] using this
  have f : famNum P = famNum P' := (same_counts_iff_same_number P P').1 hP
  refine ⟨by rw [effect, effect, k], ?_⟩
  simp only [returned, runScore_eq eps T hT, f, show runNum [w] = runNum [w'] by simp [runNum, k], List.length_singleton]

/-- A run, turned right round, has the effect that is left over from the unit. -/
theorem what_is_left_over_is_a_runs_effect_too (w : List (RMove n)) : ∃ w' : List (RMove n), effect w' = 1 - effect w := by
  obtain ⟨t, ht⟩ := the_turn_right_round_is_a_run (n := n)
  refine ⟨t ++ w, ?_⟩
  rw [effect, effect, ract_app, ht, neg_one_mul, conjTranspose_neg]; module

include heps hT in
/-- **3. A question with two answers.** For each run there is another with which it makes a whole: the two effects add to the
unit, and on every family of preparations the two numbers returned add to one. -/
theorem each_run_and_what_is_left_over (w : List (RMove n)) : ∃ w' : List (RMove n), effect w + effect w' = 1 ∧
    ∀ P : Prep n, returned eps T P.1 [w] + returned eps T P.1 [w'] = 1 := by
  obtain ⟨w', h⟩ := what_is_left_over_is_a_runs_effect_too w
  have s : effect w + effect w' = 1 := by rw [h]; abel
  refine ⟨w', s, fun P => ?_⟩
  have r : ∀ v, returned eps T P.1 [v] = stateOf P (effect v) := fun v => by
    rw [(what_is_returned_is_the_states_reading eps heps T hT P [v] (by simp)).1, effectOf_one]
  have one : stateOf P 1 = 1 := by
    simp only [stateOf, LinearMap.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ (size_pos P).ne'
  rw [r, r, ← map_add, s, one]

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hT hC in
/-- **4. On a merged family of preparations the number is made of the bills of completed runs, and of nothing else.** Let the
members be states with no record kept. For each member `x` and each member `y`: from `x`, do the run, test for `y`, and draw what
reads marked; and do the same with nothing between. Every one of these is a run of the context, inside the capacity. The
number returned is one half, and half of the first bills over the second, each taken less half of the whole bill. The two
sums are over the same pairs, so the reference is the same whatever run is asked about. -/
theorem what_a_merged_preparation_returns_to_one_run_is_made_of_completed_bills (w : List (RMove n)) (X : List (StM m n))
    (hX : ∀ x ∈ X, x.2 = ∅) :
    let rd := fun x : StM m n => readAgainst (m.outs n x.1)
    let half := (calibration e n (resource n (whole n).val) : ℝ) / 2
    (∀ v : List (RMove n), ∀ x ∈ X, ∀ y ∈ X,
      CtM m e C n x ⟨n, testWord (holdsOf v ++ T (rd y)) (marked (doneTo (holdsOf v ++ T (rd y)) (rd x)))⟩) ∧
    returned (e : ℝ) T (X.map rd) [w] = 1 / 2 +
      (X.map fun y => (X.map fun x => paid e T w (rd y) (rd x) - half).sum).sum /
        (2 * (X.map fun y => (X.map fun x => paid e T [] (rd y) (rd x) - half).sum).sum) := by
  intro rd half
  have each := fun (v : List (RMove n)) (y x : StM m n) (hx : x.2 = ∅) =>
    each_closed_experiment_is_one_run m e C hC T hT (rd y) v x hx
  refine ⟨fun v x hx y _ => (each v y x (hX x hx)).2.1, ?_⟩
  have sum : ∀ v : List (RMove n), runScore (e : ℝ) T (X.map rd) [v] (X.map rd) =
      (X.map fun y => (X.map fun x => paid e T v (rd y) (rd x) - half).sum).sum := by
    intro v
    rw [a_familys_score_is_its_members_sum (e : ℝ) T hT, List.map_map]
    congr 1
    refine List.map_congr_left fun y _ => ?_
    simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.map_map]
    congr 1
    exact List.map_congr_left fun x hx => (each v y x (hX x hx)).2.2
  rw [returned, sum, sum]
  simp only [List.length_singleton, Nat.cast_one, mul_one]

include hC in
/-- **5. K2's clauses, together, on the rebuilt occupant, with effects read of one run at a time.** Held rings made of anything,
two or more read against ring 0; `e` the least cost; any choice of a test for each reading. A merged family of runs has
completed scores, and they are linear; no effect is claimed for it. The other clauses are Sib's. -/
theorem K2_with_effects_of_one_run_at_a_time (he : 0 < e) (hn : 2 ≤ n) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) :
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
    (effect ([] : List (RMove n)) = 1 ∧ (∀ P : Prep n, returned (e : ℝ) T P.1 [[]] = 1) ∧
      (∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ P : Prep n, stateOf P E = 1) → E = 1) ∧
      ∀ p : Outs n, testWord (T p) (marked (doneTo (T p) p)) ≠ Word.nil n) ∧
    -- physical realization: an effect is read of one run, on every merged preparation, off the classes on both sides, and
    -- from the bills of completed runs with one reference; and these effects give every self-adjoint class
    ((∀ (P : Prep n) (w : List (RMove n)), returned (e : ℝ) T P.1 [w] = stateOf P (effect w)) ∧
      (∀ w w' : List (RMove n), StrongEq (e : ℝ) T [w] [w'] → ∀ P P' : List (Outs n), (∀ i, oriented P i = oriented P' i) →
        effect w = effect w' ∧ returned (e : ℝ) T P [w] = returned (e : ℝ) T P' [w']) ∧
      (∀ (w : List (RMove n)) (X : List (StM m n)), (∀ x ∈ X, x.2 = ∅) →
        let rd := fun x : StM m n => readAgainst (m.outs n x.1)
        let half := (calibration e n (resource n (whole n).val) : ℝ) / 2
        (∀ v : List (RMove n), ∀ x ∈ X, ∀ y ∈ X,
          CtM m e C n x ⟨n, testWord (holdsOf v ++ T (rd y)) (marked (doneTo (holdsOf v ++ T (rd y)) (rd x)))⟩) ∧
        returned (e : ℝ) T (X.map rd) [w] = 1 / 2 +
          (X.map fun y => (X.map fun x => paid e T w (rd y) (rd x) - half).sum).sum /
            (2 * (X.map fun y => (X.map fun x => paid e T [] (rd y) (rd x) - half).sum).sum)) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, Aᴴ = A → A ∈ Submodule.span ℝ (Set.range (effect (n := n)))) ∧
    -- order soundness, and each run's effect with what is left over
    ((∀ w : List (RMove n), (effect w).PosSemidef ∧ (1 - effect w).PosSemidef) ∧
      (∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ P : Prep n, 0 ≤ stateOf P E ∧ stateOf P E ≤ 1) →
        E.PosSemidef ∧ (1 - E).PosSemidef) ∧
      ∀ w : List (RMove n), ∃ w' : List (RMove n), effect w + effect w' = 1 ∧
        ∀ P : Prep n, returned (e : ℝ) T P.1 [w] + returned (e : ℝ) T P.1 [w'] = 1) ∧
    -- every state extends to a positive unital one, by one density
    ∀ L : List (Prep n), L ≠ [] → stateOfMany L 1 = 1 ∧ (∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → 0 ≤ stateOfMany L A) ∧
      (densityOfMany L).PosSemidef ∧ (densityOfMany L).trace = 1 ∧ ∀ X, stateOfMany L X = (densityOfMany L * X).trace.re := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  obtain ⟨a, b, c, d, d', f, g, ⟨u1, u2, u3, u4⟩, ⟨r1, _, r3⟩, ⟨_, o2⟩, x⟩ := K2_on_the_rebuilt_occupant m e C hC he hn T hT
  exact ⟨a, b, c, d, d', f, g, ⟨(effectOf_one []).symm.trans u1, u2, u3, u4⟩,
    ⟨fun P w => (r1 P [w] (by simp)).trans (by rw [effectOf_one]),
      fun w w' h P P' hP => what_one_run_returns_is_read_off_the_classes _ en T hT w w' h P P' hP,
      fun w X hX => what_a_merged_preparation_returns_to_one_run_is_made_of_completed_bills T hT m e C hC w X hX, r3⟩,
    ⟨effect_is_between, o2, each_run_and_what_is_left_over _ en T hT⟩, x⟩

end APFBuilder.K2OneRun

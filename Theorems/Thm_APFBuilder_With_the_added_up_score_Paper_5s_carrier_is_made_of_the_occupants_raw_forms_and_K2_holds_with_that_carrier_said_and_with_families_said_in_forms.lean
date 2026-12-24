/-
name: APFBuilder_With_the_added_up_score_Paper_5s_carrier_is_made_of_the_occupants_raw_forms_and_K2_holds_with_that_carrier_said_and_with_families_said_in_forms
title: With the added up score Paper 5s carrier is made of the occupants raw forms and K2 holds with that carrier said and with families said in forms
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Results of Sib and the builder already on the tree, said again with a family scored by its members own scores added up (record 276, Auditor 316; after Sibs trial of 23 December and builder/673), 23 December 2026. No landed file is changed. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 told_alike_exactly_when_one_number, told_alike_is_an_equivalence, one_on_the_carrier, the_carrier_keeps_the_counts, one_raw_state_on_the_carrier, the_number_on_the_carrier, no_carrier_is_less, the_shadow, nothing_to_every_test_is_nought, Paper_5s_carrier_is_made_of_raw_forms, the_carrier_is_the_raw_form, K2_with_its_carrier, a_family_on_the_carrier_is_its_form, of_one_raw_state, K2_with_its_carrier_in_forms.
note: A familys score is its members own scores added up (record 276, a disclosed reading on the fixed fragment). It is the older score, number for number. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_With_the_added_up_score_K2_K4_K5_and_the_closing_theorem_hold_with_the_rule_for_what_follows_a_kept_record_left_open
import Theorems.Thm_APFBuilder_With_the_added_up_score_K3_holds_in_forms_with_the_circle_exact_and_at_any_numbers_the_two_ended_score_is_the_bills_and_no_more
import Theorems.Thm_APFBuilder_With_a_family_scored_by_its_members_own_scores_added_up_it_is_told_by_its_net_counts_and_the_first_facts_on_scores_shares_and_the_readout_hold_as_they_did
import Theorems.Thm_APFBuilder_With_the_added_up_score_one_drawing_one_number_and_the_grid_hold_in_forms_and_so_do_the_fields_end_and_the_older_K5_end_on_two_held_rings
import Definitions.Def_APFBuilder_AFamilysScoreAsItsMembersOwnScoresAddedUpAndWhatTheEndsSayBuiltOnIt
import Theorems.Thm_APFBuilder_The_carrier_Paper_5_builds_from_K1s_score_alone_is_made_of_raw_forms_of_the_occupant_and_is_all_the_vectors_each_form_tells_its_whole_paid_future_and_K2_is_said_on_it
import Theorems.Thm_APFBuilder_A_merged_familys_place_on_the_carrier_is_its_form_beside_every_other_family_with_no_score_in_it_and_two_ways_that_cancel_leave_nothing_however_many_there_were

set_option autoImplicit false

section

namespace APFBuilder.AddedUp

open APFBuilder.RawCarrier

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K1FromTheTable APFBuilder.K1Closed APFBuilder.StatesAsForms APFBuilder.AnyRule LawsOfForm Matrix

variable {n : ℕ}

variable (e : ℝ) (he : 0 < e) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include he hT in
/-- **3. The carrier is the number.** Two families are told alike exactly when their numbers are one. The idle run is enough. -/
theorem told_alike_exactly_when_one_number (P P' : List (Outs n)) : ToldAlike e T P P' ↔ famNum P = famNum P' := by
  refine ⟨fun h => ?_, fun h E S => by rw [runScore_eq e T hT, runScore_eq e T hT, h]⟩
  let g : (Fin n → ℂ) → (Fin n → ℂ) →ₗ[ℝ] ℝ := fun x =>
    { toFun := fun y => twoEnded x y 1
      map_add' := fun a b => by simp [twoEnded, star_add, add_dotProduct]
      map_smul' := fun c a => by simp [twoEnded, smul_dotProduct] }
  have k : g (famNum P) = g (famNum P') := APFSib.SaidInBills.told_by_the_families _ _ fun E => by
    have q := h E [[]]
    rw [runScore_eq e T hT, runScore_eq e T hT, nothing_done] at q
    exact mul_left_cancel₀ he.ne' q
  have z := congrArg (fun f : (Fin n → ℂ) →ₗ[ℝ] ℝ => f (famNum P - famNum P')) k
  refine sub_eq_zero.1 (against_itself _ ?_)
  have z' : twoEnded (famNum P) (famNum P - famNum P') 1 = twoEnded (famNum P') (famNum P - famNum P') 1 := z
  have d : twoEnded (famNum P - famNum P') (famNum P - famNum P') 1 =
      twoEnded (famNum P) (famNum P - famNum P') 1 - twoEnded (famNum P') (famNum P - famNum P') 1 := by simp [twoEnded]; ring
  rw [d, z', sub_self]

theorem told_alike_is_an_equivalence : Equivalence (ToldAlike e T) := ⟨fun _ _ _ => rfl, fun h E S => (h E S).symm, fun h h' E S => (h E S).trans (h' E S)⟩

theorem one_on_the_carrier (P P' : List (Outs n)) : carried e T P = carried e T P' ↔ ToldAlike e T P P' :=
  Equivalence.quot_mk_eq_iff (told_alike_is_an_equivalence e T) P P'

include he hT in
/-- **4. A family keeps its signed counts and no more.** These are the counts that K1's end speaks of. -/
theorem the_carrier_keeps_the_counts (P P' : List (Outs n)) : carried e T P = carried e T P' ↔ ∀ i, oriented P i = oriented P' i :=
  (one_on_the_carrier e T P P').trans ((told_alike_exactly_when_one_number e he T hT P P').trans (same_counts_iff_same_number P P').symm)

include he hT in
/-- **5. One raw state on the carrier** is its raw form: neither tells more than the other. -/
theorem one_raw_state_on_the_carrier (m : Made) (x y : Raw m n) :
    carried e T [rawReading m n x] = carried e T [rawReading m n y] ↔ rawForm m n x = rawForm m n y := by
  have one : ∀ o : Outs n, famNum [o] = phases o := fun o => by simp [famNum]
  rw [one_on_the_carrier, told_alike_exactly_when_one_number e he T hT, one, one, one_form_exactly_when_read_alike]
  exact ⟨phases_tell_all, fun h => by rw [h]⟩

include he hT in
/-- **6. The number on the carrier.** Each point of the carrier has one number and no two points have the same. Families side by side add, a family of runs acts by its matrix, and
the completed score is the two-ended score of the two numbers. -/
theorem the_number_on_the_carrier : ∃ N : Carrier e T → (Fin n → ℂ), Function.Injective N ∧ (∀ P, N (carried e T P) = famNum P) ∧
    (∀ P Q, N (carried e T (P ++ Q)) = N (carried e T P) + N (carried e T Q)) ∧
    (∀ S P, N (carried e T (endsAfter S P)) = runNum S *ᵥ N (carried e T P)) ∧
    ∀ E S P, runScore e T E S P = e * twoEnded (N (carried e T P)) (N (carried e T E)) (runNum S) := by
  refine ⟨Quot.lift famNum fun P P' h => (told_alike_exactly_when_one_number e he T hT P P').1 h, ?_, fun _ => rfl, fun P Q => famNum_append P Q,
    fun S P => endsAfter_num S P, fun E S P => runScore_eq e T hT E S P⟩
  intro a b
  induction a using Quot.ind with
  | _ P =>
  induction b using Quot.ind with
  | _ P' =>
  intro h
  exact Quot.sound ((told_alike_exactly_when_one_number e he T hT P P').2 h)

/-- **7. No carrier is less, and one that keeps nothing else is this one** (after Seeker 374). Let anything at all be kept of a family. If the scores can be told from it, families kept alike are
one here. If it also keeps nothing that no score tells, it is the carrier, point for point. -/
theorem no_carrier_is_less {K : Type*} (kept : List (Outs n) → K) (enough : ∀ P P', kept P = kept P' → ToldAlike e T P P') :
    (∀ P P', kept P = kept P' → carried e T P = carried e T P') ∧
      ((∀ P P', ToldAlike e T P P' → kept P = kept P') → ∃ F : Carrier e T → K, Function.Injective F ∧ ∀ P, F (carried e T P) = kept P) := by
  refine ⟨fun P P' h => (one_on_the_carrier e T P P').2 (enough P P' h), fun only => ⟨Quot.lift kept only, ?_, fun _ => rfl⟩⟩
  intro a b
  induction a using Quot.ind with
  | _ P =>
  induction b using Quot.ind with
  | _ P' =>
  intro h
  exact Quot.sound (enough P P' h)

include he hT in
/-- **8. The shadow** (after Seeker 374). A family scored only against itself, after every family of runs, is told up to one common unit number, and no nearer. -/
theorem the_shadow (P P' : List (Outs n)) :
    (∀ S : List (List (RMove n)), runScore e T P S P = runScore e T P' S P') ↔ ∃ u : ℂ, u * star u = 1 ∧ ∀ i, famNum P' i = u * famNum P i := by
  refine Iff.trans ⟨fun h => ?_, fun h S => ?_⟩ (Seeker.Raw374.orbit (famNum P) (famNum P'))
  · have k : twoEnded (famNum P) (famNum P) = twoEnded (famNum P') (famNum P') := APFSib.SaidInBills.told_by_the_runs _ _ fun w => by
      have q := h [w]
      rw [runScore_eq e T hT, runScore_eq e T hT, APFSib.SaidInBills.of_one_run] at q
      exact mul_left_cancel₀ he.ne' q
    exact LinearMap.ext fun M => by rw [← the_same_score, ← the_same_score, k]
  · rw [runScore_eq e T hT, runScore_eq e T hT, the_same_score, the_same_score, h]

include he hT in
/-- What every test reads as nothing is just what makes the number nought. -/
theorem nothing_to_every_test_is_nought (m : Made) : LinearMap.ker (prepReads (rawScore e T m)) = LinearMap.ker (combined m n) := by
  have one : ∀ o : Outs n, famNum [o] = phases o := fun o => by simp [famNum]
  let g : (Fin n → ℂ) → (Fin n → ℂ) →ₗ[ℝ] ℝ := fun x =>
    { toFun := fun y => twoEnded x y 1
      map_add' := fun a b => by simp [twoEnded, star_add, add_dotProduct]
      map_smul' := fun c a => by simp [twoEnded, smul_dotProduct] }
  let f : Raw m n → (Fin n → ℂ) →ₗ[ℝ] ℝ := fun y =>
    { toFun := fun x => twoEnded x (phases (rawReading m n y)) 1
      map_add' := fun a b => by simp [twoEnded, dotProduct_add]
      map_smul' := fun c a => by simp [twoEnded, dotProduct_smul] }
  have k : ∀ (c : Raw m n →₀ ℝ) (y : Raw m n), prepReads (rawScore e T m) c y = e * twoEnded (combined m n c) (phases (rawReading m n y)) 1 := by
    intro c y
    show _ = e * f y (combined m n c)
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, Pi.add_apply, ha, hb, map_add, map_add, mul_add]
    | single x t =>
        have q : rawScore e T m y x = e * f y (phases (rawReading m n x)) := by
          show runScore e T _ _ _ = _
          rw [runScore_eq e T hT, nothing_done, one, one]; rfl
        rw [combined, Finsupp.linearCombination_single, map_smul, smul_eq_mul]
        have p : prepReads (rawScore e T m) (Finsupp.single x t) y = t * rawScore e T m y x := by
          simp [prepReads]
        rw [p, q]; ring
  ext c
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  refine ⟨fun h => against_itself _ ?_, fun h => funext fun y => by rw [k, h]; simp [twoEnded]⟩
  have z : g (combined m n c) ∘ₗ combined m n = 0 := by
    refine Finsupp.lhom_ext fun y t => ?_
    have q := (k c y).symm.trans (congrFun h y)
    have q' : twoEnded (combined m n c) (phases (rawReading m n y)) 1 = 0 := (mul_eq_zero.1 q).resolve_left he.ne'
    rw [LinearMap.comp_apply, combined, Finsupp.linearCombination_single, map_smul]
    show t • twoEnded _ _ 1 = _
    rw [← combined, q', smul_zero]; rfl
  exact LinearMap.congr_fun z c

include he hT in
/-- **10. Paper 5's carrier is made of raw forms, and is all the vectors.** Paper 5 builds the space of preparations from K1's score alone: the combinations of preparations, less those that every
test reads as nothing. For the occupant's raw states that space is all the vectors of `n` complex numbers. Each raw state's class is the number of its raw form, and two raw states have
one class exactly when their raw forms are one. -/
theorem Paper_5s_carrier_is_made_of_raw_forms (m : Made) : ∃ Φ : VP (rawScore e T m) ≃ₗ[ℝ] (Fin n → ℂ),
    (∀ x, Φ (prepClass (rawScore e T m) x) = phases (rawReading m n x)) ∧
      ∀ x y, prepClass (rawScore e T m) x = prepClass (rawScore e T m) y ↔ rawForm m n x = rawForm m n y := by
  let Φ : VP (rawScore e T m) ≃ₗ[ℝ] (Fin n → ℂ) :=
    (Submodule.quotEquivOfEq _ _ (nothing_to_every_test_is_nought e he T hT m)).trans
      ((combined m n).quotKerEquivOfSurjective (LinearMap.range_eq_top.1 (raw_forms_make_every_vector m)))
  have h : ∀ x, Φ (prepClass (rawScore e T m) x) = phases (rawReading m n x) := fun x => by
    show combined m n (Finsupp.single x 1) = _
    rw [combined, Finsupp.linearCombination_single, one_smul]
  refine ⟨Φ, h, fun x y => ?_⟩
  rw [one_form_exactly_when_read_alike, ← Φ.injective.eq_iff, h, h]
  exact ⟨phases_tell_all, fun q => by rw [q]⟩

section

open APFSib.K2FixedClose APFSib.K2OneRun APFSib.K1Experiments

open scoped ComplexOrder

variable [ru : AfterARecord] (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hC hT in
/-- **K2's carrier is the raw form of the occupant,** on held rings, with the rule for a kept record left open. -/
theorem the_carrier_is_the_raw_form (he : 0 < e) :
    -- of two raw states: every word that can be done and paid for, the form, and the place on the carrier tell just the same
    (∀ x y : Raw m n, (CtAny m e C n x.1 = CtAny m e C n y.1 ↔ rawForm m n x = rawForm m n y) ∧
      (carried (e : ℝ) T [rawReading m n x] = carried (e : ℝ) T [rawReading m n y] ↔ rawForm m n x = rawForm m n y)) ∧
    -- Paper 5's own carrier, built from K1's score of raw states alone, is all the vectors; each raw state's class is the number of its raw form, and is told by the form
    (∃ Φ : VP (rawScore (e : ℝ) T m) ≃ₗ[ℝ] (Fin n → ℂ), (∀ x, Φ (prepClass (rawScore (e : ℝ) T m) x) = phases (rawReading m n x)) ∧
      ∀ x y, prepClass (rawScore (e : ℝ) T m) x = prepClass (rawScore (e : ℝ) T m) y ↔ rawForm m n x = rawForm m n y) ∧
    -- every reading is had, of a raw state that a word from the seat reaches with no record kept
    (∀ v : Outs n, ∃ (W : Word Fr n n) (x : Raw m n), resource n ⟨n, W⟩ = ∅ ∧ Executes (stepAny m) W (seatM m n) x.1 ∧ rawReading m n x = v) ∧
    -- a family of them keeps its signed counts and no more, the counts of K1's end
    (∀ P P' : List (Outs n), carried (e : ℝ) T P = carried (e : ℝ) T P' ↔ ∀ i, oriented P i = oriented P' i) ∧
    -- each point of the carrier has its own number; families side by side add, runs act by their matrices, and the score is the two-ended score
    (∃ N : Carrier (e : ℝ) T → (Fin n → ℂ), Function.Injective N ∧ (∀ P, N (carried (e : ℝ) T P) = famNum P) ∧
      (∀ P Q, N (carried (e : ℝ) T (P ++ Q)) = N (carried (e : ℝ) T P) + N (carried (e : ℝ) T Q)) ∧
      (∀ S P, N (carried (e : ℝ) T (endsAfter S P)) = runNum S *ᵥ N (carried (e : ℝ) T P)) ∧
      ∀ E S P, runScore (e : ℝ) T E S P = e * twoEnded (N (carried (e : ℝ) T P)) (N (carried (e : ℝ) T E)) (runNum S)) ∧
    -- whatever else is kept of a family, if the scores can be told from it, it holds the carrier; and it is the carrier if it keeps nothing that no score tells
    (∀ (K : Type) (kept : List (Outs n) → K), (∀ P P', kept P = kept P' → ToldAlike (e : ℝ) T P P') →
      (∀ P P', kept P = kept P' → carried (e : ℝ) T P = carried (e : ℝ) T P') ∧
        ((∀ P P', ToldAlike (e : ℝ) T P P' → kept P = kept P') → ∃ F : Carrier (e : ℝ) T → K, Function.Injective F ∧ ∀ P, F (carried (e : ℝ) T P) = kept P)) ∧
    -- scored only against itself, a family is told up to one common unit number: the shadow
    (∀ P P' : List (Outs n), (∀ S : List (List (RMove n)), runScore (e : ℝ) T P S P = runScore (e : ℝ) T P' S P') ↔
      ∃ u : ℂ, u * star u = 1 ∧ ∀ i, famNum P' i = u * famNum P i) ∧
    -- vectors that no family has: each is approached by families over their references, and the score there is the one real-linear reading that is the bill of every family
    (∀ (x : Fin n → ℂ) (d : ℝ), 0 < d → ∃ (P : List (Outs n)) (L : ℕ), 1 ≤ L ∧ ∀ r, dist ((L : ℝ)⁻¹ • famNum P r) (x r) < d) ∧
    ∀ β : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ,
      (∀ (E P : List (Outs n)) (S : List (List (RMove n))), β (famNum P) (famNum E) (runNum S) = runScore (e : ℝ) T E S P / e) →
        ∀ x y M, β x y M = twoEnded x y M := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  exact ⟨fun x y => ⟨the_raw_form_is_the_whole_future m e C hC x y, one_raw_state_on_the_carrier _ en T hT m x y⟩, Paper_5s_carrier_is_made_of_raw_forms _ en T hT m, every_raw_form_is_reached m,
    the_carrier_keeps_the_counts _ en T hT, the_number_on_the_carrier _ en T hT, fun K kept enough => no_carrier_is_less _ T kept enough,
    the_shadow _ en T hT, every_vector_is_approached,
    fun β h x y M => APFBuilder.AddedUp.at_any_numbers_it_is_the_bills_and_no_more _ en T hT β h x y M⟩

include hC hT in
/-- **K2 with its carrier said.** First that its carrier is the raw form of the occupant, then K2's clauses as they stand in `K2_for_any_rule`, word for word. -/
theorem K2_with_its_carrier (he : 0 < e) (hn : 2 ≤ n) :
    type_of% (the_carrier_is_the_raw_form T hT m e C hC he) ∧
    -- the closed-boundary architecture
    (∀ W : Word Fr n n, ((∀ x : StM m n, x.2 = ∅ → ∃ y, Executes (stepAny m) W x y) ↔ resource n ⟨n, W⟩ = ∅) ∧
      (resource n ⟨n, W⟩ = ∅ → ∃ H : Hold (n + 1), (∀ x y : StM m n, Executes (stepAny m) W x y → m.outs n y.1 = H.act (m.outs n x.1)) ∧
        (RespectsMerging H ↔ ∃ w : List (RMove n), ∀ x y : StM m n, Executes (stepAny m) W x y →
          readAgainst (m.outs n y.1) = doneTo (holdsOf w) (readAgainst (m.outs n x.1))))) ∧
    -- strong contextual congruence
    (∀ S S' : List (List (RMove n)), StrongEq (e : ℝ) T S S' →
      (∀ V Un, StrongEq (e : ℝ) T (through V S Un) (through V S' Un)) ∧
        ∀ R R', StrongEq (e : ℝ) T R R' → StrongEq (e : ℝ) T (S ++ R) (S' ++ R')) ∧
    -- completed-record context totality
    (∀ w w' : List (RMove n), (∀ o p, runScore (e : ℝ) T [o] [w] [p] = runScore (e : ℝ) T [o] [w'] [p]) ↔
      ∀ (v : Word Fr n n) (x : StM m n), x.2 = ∅ →
        ((∃ y, Executes (stepAny m) (after (holdsOf w) v) x y) ↔ ∃ y, Executes (stepAny m) (after (holdsOf w') v) x y)) ∧
    (∀ S S' : List (List (RMove n)), (∀ o p, runScore (e : ℝ) T [o] S [p] = runScore (e : ℝ) T [o] S' [p]) ↔
      ∀ P i, oriented (endsAfter S P) i = oriented (endsAfter S' P) i) ∧
    -- linear score separation, and the full involutive readout quotient
    (∀ X : Formal n, X ∈ nullCont (e : ℝ) T ↔ X ∈ nullScore (e : ℝ)) ∧
    (Function.Surjective (mat n) ∧ (∀ X, mat n X = 0 ↔ X ∈ nullCont (e : ℝ) T) ∧ (∀ X, mat n (walkBack n X).unop = (mat n X)ᴴ)) ∧
    -- every question descends to the strong classes, of the runs and of the preparations
    (∀ (L : ℕ) (S S' : List (List (RMove n))), StrongEq (e : ℝ) T S S' → ∀ P P' : List (Outs n), (∀ i, oriented P i = oriented P' i) →
      shareAt (e : ℝ) T L P S = shareAt (e : ℝ) T L P' S' ∧ effectAt L S = effectAt L S') ∧
    -- it is the state's reading of its effect, and may be asked exactly where that is sound
    (∀ L, 1 ≤ L → ∀ S : List (List (RMove n)), (∀ P : Prep n, shareAt (e : ℝ) T L P.1 S = stateOf P (effectAt L S)) ∧
      ((∀ P : Prep n, 0 ≤ shareAt (e : ℝ) T L P.1 S ∧ shareAt (e : ℝ) T L P.1 S ≤ 1) ↔
        (effectAt L S).PosSemidef ∧ (1 - effectAt L S).PosSemidef) ∧
      ((∃ S', StrongEq (e : ℝ) T S S' ∧ S'.length ≤ L) → (effectAt L S).PosSemidef ∧ (1 - effectAt L S).PosSemidef)) ∧
    -- physical realization: one loop from the seat with one close; a share of whole bills; every self-adjoint class
    (∀ b w : List (RMove n), CtAny m e C n (seatM m n) ⟨n, testWord (loop b w) (marked (doneTo (loop b w) fun _ => true))⟩ ∧
      (calibration e n (resource n ⟨n, testWord (loop b w) (marked (doneTo (loop b w) fun _ => true))⟩) : ℝ) /
          (calibration e n (resource n (whole n).val) : ℝ) =
        stateOf ⟨[doneTo (holdsOf b) fun _ => true], a_single_preparation_is_not_nothing (le_trans one_le_two hn) _⟩ (effectAt 1 [w])) ∧
    (∀ S : List (List (RMove n)), S ≠ [] → ∀ x : StM m n, x.2 = ∅ → let p := readAgainst (m.outs n x.1)
      shareAt (e : ℝ) T S.length [p] S = (S.map (billOf e T p)).sum / (S.length * (calibration e n (resource n (whole n).val) : ℝ))) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ, Aᴴ = A → A ∈ Submodule.span ℝ (Set.range fun w : List (RMove n) => effectAt 1 [w])) ∧
    -- the certain effect
    ((∀ L, 1 ≤ L → effectAt L (reference n L) = 1 ∧ ∀ P : Prep n, shareAt (e : ℝ) T L P.1 (reference n L) = 1) ∧
      (∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ P : Prep n, stateOf P E = 1) → E = 1) ∧
      ∀ p : Outs n, testWord (T p) (marked (doneTo (T p) p)) ≠ Word.nil n) ∧
    -- order soundness
    (∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ P : Prep n, 0 ≤ stateOf P E ∧ stateOf P E ≤ 1) → E.PosSemidef ∧ (1 - E).PosSemidef) ∧
    -- every state extends to a positive unital one, by one density
    ∀ L : List (Prep n), L ≠ [] → stateOfMany L 1 = 1 ∧ (∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → 0 ≤ stateOfMany L A) ∧
      (densityOfMany L).PosSemidef ∧ (densityOfMany L).trace = 1 ∧ ∀ X, stateOfMany L X = (densityOfMany L * X).trace.re :=
  ⟨the_carrier_is_the_raw_form T hT m e C hC he, K2_for_any_rule T hT m e C hC he hn⟩

end

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFBuilder.FamilyHalf

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K1FromTheTable APFBuilder.K1Closed APFBuilder.StatesAsForms APFBuilder.AnyRule LawsOfForm Matrix

open APFBuilder.RawCarrier APFBuilder.FamiliesAsForms

variable {n : ℕ}

variable (e : ℝ) (he : 0 < e) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include he in
/-- **1. A family's place on the carrier is its form:** neither tells more than the other. -/
theorem a_family_on_the_carrier_is_its_form (P P' : List (Outs n)) : carried e T P = carried e T P' ↔ OneFormBesideEvery T P P' :=
  (one_on_the_carrier e T P P').trans (forall_congr' fun E => forall_congr' fun S => (its_own_reverse_exactly_when_paid_alike e he.ne' (endsOf T E S P) (endsOf T E S P')).symm)

include hT in
/-- **3. Of one raw state it is record 270's form.** -/
theorem of_one_raw_state (m : Made) (x y : Raw m n) : OneFormBesideEvery T [rawReading m n x] [rawReading m n y] ↔ rawForm m n x = rawForm m n y :=
  (a_family_on_the_carrier_is_its_form 1 one_pos T _ _).symm.trans (one_raw_state_on_the_carrier 1 one_pos T hT m x y)

section

variable [ru : AfterARecord] (m : Made) (q : NNReal) (C : ℕ → NNReal) (hC : ∀ g, q * (2 * g : ℕ) ≤ C g)

include hC hT in
/-- **K2 with its carrier said of families in forms:** a family's place on the carrier is its form, of one raw state it is the raw form, and then K2 with its carrier as on the tree. -/
theorem K2_with_its_carrier_in_forms (hq : 0 < q) (hn : 2 ≤ n) :
    ((∀ P P' : List (Outs n), carried (q : ℝ) T P = carried (q : ℝ) T P' ↔ OneFormBesideEvery T P P') ∧
      ∀ x y : Raw m n, OneFormBesideEvery T [rawReading m n x] [rawReading m n y] ↔ rawForm m n x = rawForm m n y) ∧
    type_of% (K2_with_its_carrier T hT m q C hC hq hn) :=
  ⟨⟨a_family_on_the_carrier_is_its_form _ (by exact_mod_cast hq) T, of_one_raw_state T hT m⟩, K2_with_its_carrier T hT m q C hC hq hn⟩

end

end APFBuilder.AddedUp

end

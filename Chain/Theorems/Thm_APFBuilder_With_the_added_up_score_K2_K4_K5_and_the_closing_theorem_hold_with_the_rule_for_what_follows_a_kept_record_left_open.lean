/-
name: APFBuilder_With_the_added_up_score_K2_K4_K5_and_the_closing_theorem_hold_with_the_rule_for_what_follows_a_kept_record_left_open
title: With the added up score K2 K4 K5 and the closing theorem hold with the rule for what follows a kept record left open
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Results of Sib and the builder already on the tree, said again with a family scored by its members own scores added up (record 276, Auditor 316; after Sibs trial of 23 December and builder/673), 23 December 2026. No landed file is changed. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 each_closed_experiment_is_one_run, completed_record_totality, what_one_preparation_returns_is_the_share_of_the_whole_bill, one_fixed_close, for_one_preparation_it_is_a_share_of_whole_bills, K2_for_any_rule, K4_for_any_rule, K5_for_any_rule, the_closing_theorem_for_any_rule.
note: A familys score is its members own scores added up (record 276, a disclosed reading on the fixed fragment). It is the older score, number for number. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_With_a_family_scored_by_its_members_own_scores_added_up_it_is_told_by_its_net_counts_and_the_first_facts_on_scores_shares_and_the_readout_hold_as_they_did
import Theorems.Thm_APFBuilder_With_the_added_up_score_every_change_is_a_channel_the_far_end_holds_as_ruled_and_on_a_state_of_each_of_two_members_the_shares_multiply
import Theorems.Thm_APFBuilder_With_the_added_up_score_a_question_is_a_states_reading_of_its_effect_one_members_question_is_answered_as_if_alone_and_loops_are_told_by_completed_scores
import Definitions.Def_APFBuilder_TheFragmentItsSoundFormItsChangesAndTwoMembersTogetherOnTheAddedUpScore
import Definitions.Def_APFBuilder_AFamilysScoreAsItsMembersOwnScoresAddedUpAndWhatTheEndsSayBuiltOnIt
import Theorems.Thm_APFBuilder_K2_to_K5_and_the_closing_theorem_are_proved_on_the_rebuilt_occupant_with_the_rule_for_what_follows_a_kept_record_left_open_and_the_five_on_the_tree_are_had_from_them

set_option autoImplicit false

section

namespace APFBuilder.AddedUp

open APFBuilder.AnyRule

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

section

open APFSib.K2OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

variable {n : ℕ}

variable (m : Made)

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

include hC in
/-- **5. Each closed experiment is one completed run of the occupant's own context.** Prepare `x`, do the run `w`, run
any test of `e`, and draw what then reads marked. The run is there from every preparation, inside the capacity; it
keeps no record until it draws; and its bill, less half of the whole bill, is the score. -/
theorem each_closed_experiment_is_one_run (T : Outs n → List (Hold n)) (_hT : ∀ e, Tests (T e) e) (e : Outs n)
    (w : List (RMove n)) (x : StM m n) (hx : x.2 = ∅) :
    let l := holdsOf w ++ T e
    let S := marked (doneTo l (readAgainst (m.outs n x.1)))
    (∃ z y : StM m n, z.2 = ∅ ∧ Executes (stepAny m) (after l (Word.nil n)) x z ∧ Executes (stepAny m) (testWord l S) x y ∧ drawn (testWord l S) = S) ∧
    CtAny m eps C n x ⟨n, testWord l S⟩ ∧
    runScore (eps : ℝ) T [e] [w] [readAgainst (m.outs n x.1)] =
      (calibration eps n (resource n ⟨n, testWord l S⟩) : ℝ) - (calibration eps n (resource n (whole n).val) : ℝ) / 2 := by
  intro l S
  obtain ⟨⟨z, y, h1, h2, h3, h4, _⟩, h5, h6⟩ := APFBuilder.AnyRule.the_completed_run m eps C hC l x hx
  refine ⟨⟨z, y, h1, h2, h3, h4⟩, h5, ?_⟩
  rw [h6, the_whole_reading_costs_two_epsilon_a_ring]
  show membersBills (eps : ℝ) (endsOf T [e] [w] [readAgainst (m.outs n x.1)]) = _
  rw [show endsOf T [e] [w] [readAgainst (m.outs n x.1)] = [doneTo l (readAgainst (m.outs n x.1))] by simp [endsOf, l],
    of_one_it_is_the_bill_less_half_the_whole]
  push_cast; ring

end

section

open APFSib.K2OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

variable (m : Made)

include heps hT in
/-- **4. Completed-record totality.** Two closed runs score alike in every completed experiment exactly when, from every
preparation, every process of the context that can follow the one can follow the other, whatever holds it does and
whatever records it draws. The records that such a process keeps, and its bill, are its own drawings either way. So every
difference that a record can show is shown by a completed score. -/
theorem completed_record_totality (w w' : List (RMove n)) :
    (∀ e p, runScore eps T [e] [w] [p] = runScore eps T [e] [w'] [p]) ↔
      ∀ (v : Word Fr n n) (x : StM m n), x.2 = ∅ →
        ((∃ y, Executes (stepAny m) (after (holdsOf w) v) x y) ↔ ∃ y, Executes (stepAny m) (after (holdsOf w') v) x y) := by
  have k := strongly_equivalent_exactly_when_scored_alike eps heps T hT [w] [w']
  have num : ∀ w : List (RMove n), runNum [w] = ract w := fun w => by simp [runNum]
  rw [← k.1, k.2, num, num]
  constructor
  · intro h v x hx
    rw [APFBuilder.AnyRule.what_runs_after_holds m _ _ _ hx, APFBuilder.AnyRule.what_runs_after_holds m _ _ _ hx]
    have : ∀ o, doneTo (holdsOf w) o = doneTo (holdsOf w') o := fun o => phases_tell_all (by
      rw [a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, h])
    rw [this]
  · intro h
    refine the_scores_tell_maps_apart _ _ fun e p => ?_
    have same : ∀ o, doneTo (holdsOf w) o = doneTo (holdsOf w') o := by
      have half : ∀ a b : List (RMove n), (∀ (v : Word Fr n n) (x : StM m n), x.2 = ∅ →
          (∃ y, Executes (stepAny m) (after (holdsOf a) v) x y) → ∃ y, Executes (stepAny m) (after (holdsOf b) v) x y) →
          ∀ o i, doneTo (holdsOf a) o i = true → doneTo (holdsOf b) o i = true := by
        intro a b hab o i hi
        obtain ⟨x, hx⟩ := m.every n (place o)
        have rx : readAgainst (m.outs n x) = o := by rw [hx, every_combination_is_held]
        obtain ⟨z, h1, h2, _⟩ := APFBuilder.AnyRule.holds_run m (holdsOf a) (x, ∅) rfl
        have := hab (Word.cons (Fr.draw i) (Word.nil n)) (x, ∅) rfl ((APFBuilder.AnyRule.what_runs_after_holds m _ _ _ rfl).2
          ⟨z, h1, h2, _, _, ⟨rfl, by rw [h2]; show doneTo _ (readAgainst (m.outs n x)) i = true; rw [rx]; exact hi⟩, rfl⟩)
        obtain ⟨z', _, h2', y, u, ⟨_, ht⟩, _⟩ := (APFBuilder.AnyRule.what_runs_after_holds m _ _ _ rfl).1 this
        rw [h2'] at ht
        rwa [← rx]
      intro o; funext i
      have a := half w w' (fun v x hx => (h v x hx).1) o i
      have b := half w' w (fun v x hx => (h v x hx).2) o i
      cases h1 : doneTo (holdsOf w) o i <;> cases h2 : doneTo (holdsOf w') o i <;> simp_all
    have := a_run_does_what_its_matrix_does w p
    rw [same, a_run_does_what_its_matrix_does] at this
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, this]

end

section

open APFSib.K2OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open scoped ComplexOrder

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hT hC in
/-- **3. For one preparation and one run it is a share of a bill.** Prepare `x`, do the run, and run the test of `x`. The
run is there, inside the capacity, and what it pays, over the whole bill, is what `x` returns to the run. -/
theorem what_one_preparation_returns_is_the_share_of_the_whole_bill (he : 0 < e) (hn : 1 ≤ n) (w : List (RMove n))
    (x : StM m n) (hx : x.2 = ∅) :
    let p := readAgainst (m.outs n x.1)
    let l := holdsOf w ++ T p
    CtAny m e C n x ⟨n, testWord l (marked (doneTo l p))⟩ ∧
      returned (e : ℝ) T [p] [w] = (calibration e n (resource n ⟨n, testWord l (marked (doneTo l p))⟩) : ℝ) /
        (calibration e n (resource n (whole n).val) : ℝ) := by
  intro p l
  obtain ⟨_, h2, h3⟩ := each_closed_experiment_is_one_run m e C hC T hT p w x hx
  obtain ⟨_, _, h4⟩ := each_closed_experiment_is_one_run m e C hC T hT p [] x hx
  refine ⟨h2, ?_⟩
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have nn : (0 : ℝ) < n := by exact_mod_cast hn
  have full : runScore (e : ℝ) T [p] [[]] [p] = e * n := by
    rw [h4]
    have t : marked (doneTo (holdsOf [] ++ T p) (readAgainst (m.outs n x.1))) = Finset.univ := by
      show marked (doneTo (T p) p) = _
      rw [hT p]; ext i; simp [marked]
    rw [t, bill, testWord_draws, the_whole_reading_costs_two_epsilon_a_ring]
    simp [Finset.card_univ]; ring
  have wb : (calibration e n (resource n (whole n).val) : ℝ) = 2 * (e * n) := by
    rw [the_whole_reading_costs_two_epsilon_a_ring]; push_cast; ring
  unfold returned
  rw [full, h3, wb]
  simp only [List.length_cons, List.length_nil]
  field_simp
  push_cast
  ring

end

section

open APFSib.K2FixedClose

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant

variable {n : ℕ}

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hC in
/-- **2. One fixed close for every preparation.** Start at the seat, prepare through `b`, do the run `w`, go back through
`b`, and draw what then reads marked. The loop is there, inside the capacity. What it pays, over the whole bill, is the
reading of the run's effect at the state that `b` prepares. Only the preparation, and the same way back, hang on the
state. The start, the run asked about, and the close are the same for all. -/
theorem one_fixed_close (he : 0 < e) (hn : 1 ≤ n) (b w : List (RMove n)) :
    let p := doneTo (holdsOf b) fun _ => true
    let S := marked (doneTo (loop b w) fun _ => true)
    CtAny m e C n (seatM m n) ⟨n, testWord (loop b w) S⟩ ∧
      (calibration e n (resource n ⟨n, testWord (loop b w) S⟩) : ℝ) / (calibration e n (resource n (whole n).val) : ℝ) =
        stateOf ⟨[p], a_single_preparation_is_not_nothing hn p⟩ (effect w) := by
  intro p S
  have seat : readAgainst (m.outs n (seatM m n).1) = fun _ => true := funext fun o => seatM_reads m n o
  have ct := (APFBuilder.AnyRule.the_completed_run m e C hC (loop b w) (seatM m n) rfl).2.1
  rw [seat] at ct
  refine ⟨ct, ?_⟩
  obtain ⟨x, hx⟩ := m.every n (place p)
  have rx : readAgainst (m.outs n x) = p := by rw [hx, every_combination_is_held]
  let T : Outs n → List (Hold n) := fun o => [toSeat o]
  have hT : ∀ o, Tests (T o) o := every_reading_has_a_test
  have share := (what_one_preparation_returns_is_the_share_of_the_whole_bill T hT m e C hC he hn w (x, ∅) rfl).2
  simp only [rx] at share
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have c : (marked (doneTo (holdsOf w ++ T p) p)).card = S.card := by
    show _ = (marked (doneTo (loop b w) fun _ => true)).card
    rw [loop, doneTo_append, doneTo_append, doneTo_append, what_reads_marked_at_the_end _ _ _ (hT p),
      what_reads_marked_at_the_end _ _ _ (the_test_is_the_preparation_walked_back b)]
  have cal : calibration e n (resource n ⟨n, testWord (loop b w) S⟩) =
      calibration e n (resource n ⟨n, testWord (holdsOf w ++ T p) (marked (doneTo (holdsOf w ++ T p) p))⟩) := by
    rw [bill, bill, testWord_draws, testWord_draws, c]
  rw [← effectOf_one, ← (what_is_returned_is_the_states_reading (e : ℝ) en T hT ⟨[p], a_single_preparation_is_not_nothing hn p⟩ [w] (by simp)).1,
    share, cal]

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

end

section

open APFSib.K2FixedClose

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hC hT in
/-- **4. For one preparation the question is a share of whole bills.** Let `S` have as many runs as the question's
reference. What is paid is exactly the bills of its completed runs, each of them there and inside the capacity, and what
it is over is that many whole bills. So of two strongly equivalent families with that many runs, the bills come to the same. -/
theorem for_one_preparation_it_is_a_share_of_whole_bills (S : List (List (RMove n)))
    (x : StM m n) (hx : x.2 = ∅) :
    let p := readAgainst (m.outs n x.1)
    (∀ w ∈ S, CtAny m e C n x ⟨n, testWord (holdsOf w ++ T p) (marked (doneTo (holdsOf w ++ T p) p))⟩) ∧
      paidAt (e : ℝ) T S.length [p] S = (S.map (billOf e T p)).sum ∧
      paidAt (e : ℝ) T S.length [p] (reference n S.length) = S.length * (calibration e n (resource n (whole n).val) : ℝ) ∧
      shareAt (e : ℝ) T S.length [p] S = (S.map (billOf e T p)).sum / (S.length * (calibration e n (resource n (whole n).val) : ℝ)) := by
  intro p
  have one : ∀ w, CtAny m e C n x ⟨n, testWord (holdsOf w ++ T p) (marked (doneTo (holdsOf w ++ T p) p))⟩ ∧
      runScore (e : ℝ) T [p] [w] [p] = billOf e T p w - (calibration e n (resource n (whole n).val) : ℝ) / 2 := fun w =>
    (each_closed_experiment_is_one_run m e C hC T hT p w x hx).2
  have wb : (calibration e n (resource n (whole n).val) : ℝ) = 2 * (e * n) := by
    rw [the_whole_reading_costs_two_epsilon_a_ring]; push_cast; ring
  have size : twoEnded (famNum [p]) (famNum [p]) 1 = n := by
    have h := the_score_counts_what_is_read_alike p p
    have a : alike p p = 2 * n := by simp [alike, Finset.card_univ, mul_comm]
    rw [a, score_eq] at h
    simp only [famNum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, twoEnded, LinearMap.coe_mk, AddHom.coe_mk,
      one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply]
    push_cast at h; linarith
  have paid : ∀ S : List (List (RMove n)), paidAt (e : ℝ) T S.length [p] S = (S.map (billOf e T p)).sum := by
    intro S
    induction S with
    | nil => rw [paidAt_eq _ T hT]; simp [runNum]
    | cons w S ih =>
        rw [paidAt_eq _ T hT, size] at ih ⊢
        have s := (one w).2
        rw [runScore_eq _ T hT, wb, show runNum [w] = ract w by simp [runNum]] at s
        rw [List.map_cons, List.sum_cons, ← ih, show runNum (w :: S) = ract w + runNum S from rfl, map_add]
        push_cast [List.length_cons]
        linarith
  have ref : paidAt (e : ℝ) T S.length [p] (reference n S.length) = S.length * (calibration e n (resource n (whole n).val) : ℝ) := by
    rw [paidAt_eq _ T hT, reference_num, map_smul, size, smul_eq_mul, wb]; ring
  exact ⟨fun w _ => (one w).1, paid S, ref, by rw [shareAt, paid, ref]⟩

include hC hT in
/-- **K2's clauses on the rebuilt occupant, with every question carrying its own reference.** As `K2_on_the_rebuilt_occupant`,
with what is returned to a family of runs put right after Auditor 281. -/
theorem K2_for_any_rule (he : 0 < e) (hn : 2 ≤ n) :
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
      (densityOfMany L).PosSemidef ∧ (densityOfMany L).trace = 1 ∧ ∀ X, stateOfMany L X = (densityOfMany L * X).trace.re := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : 1 ≤ n := le_trans one_le_two hn
  have one := (which_effects_are_asked (n := n)).1
  refine ⟨fun W => ⟨(APFBuilder.AnyRule.a_process_follows_every_preparation_exactly_when_it_keeps_no_record m W).1,
      APFBuilder.AnyRule.the_closed_processes_of_merged_families_are_the_runs m hn W⟩,
    strong_equivalence_is_a_congruence _ en T hT, completed_record_totality _ en T hT m,
    completed_record_totality_of_families _ en T hT, linear_score_separation _ en T hT,
    ⟨mat_onto, (the_closed_readout_quotient _ en T hT).2.1, the_adjoint_is_the_walk_back⟩,
    fun L S S' h P P' hP => ⟨(a_question_descends _ en T hT L S S' h P P' hP).2.1, (a_question_descends _ en T hT L S S' h P P' hP).2.2.1⟩,
    fun L hL S => ⟨fun P => (a_question_is_the_states_reading _ en T hT L hL P S).2, where_a_question_may_be_asked _ en T hT L hL S⟩,
    fun b w => by rw [one]; exact one_fixed_close m e C hC he h1 b w,
    fun S _ x hx => (for_one_preparation_it_is_a_share_of_whole_bills T hT m e C hC S x hx).2.2.2,
    fun A hA => by simp only [one]; exact every_self_adjoint_class_is_run.1 A hA,
    ⟨fun L hL => ⟨?_, fun P => ?_⟩, (the_certain_effect _ en T hT).2.2.1,
      fun p => (the_certain_effect_is_not_the_identity_channel T hT e h1 p).2.2.2.2⟩,
    order_soundness.1, fun L hL => ?_⟩
  · have l0 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    rw [effectAt, reference_num, conjTranspose_smul, conjTranspose_one, star_trivial, ← two_smul ℝ, smul_smul, smul_smul, ← add_smul]
    rw [show (1 / 2 : ℝ) + 1 / (4 * L) * 2 * L = 1 by field_simp; norm_num, one_smul]
  · exact div_self (a_question_is_the_states_reading _ en T hT L hL P []).1.ne'
  · obtain ⟨a, b, c, d, f, _⟩ := every_state_extends_to_a_positive_one L hL
    exact ⟨a, b, c, d, f⟩

end

section

open APFSib.K4OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K3OnTheOccupant

variable {m n : ℕ}

/-- **K4 on the rebuilt occupant.** For any made occupant `M`, floor `e` and capacity that covers each context's whole
drawing, and any `m, n ≥ 2`: in the context of `m * n` rings the two members' closed readout algebras have embeddings that
are run, commute, start from nothing, turn as one with the context, and generate it. -/
theorem K4_for_any_rule (M : Made) (e : NNReal) (he : 0 < e) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (T₁ : Outs m → List (Hold m)) (h₁ : ∀ o, Tests (T₁ o) o) (T₂ : Outs n → List (Hold n))
    (h₂ : ∀ o, Tests (T₂ o) o) (T : Outs (m * n) → List (Hold (m * n))) (hT : ∀ o, Tests (T o) o) :
    -- the embeddings are of runs: a member's run, done on the context, has the embedded matrix; and they pass to the merged
    -- classes, so that what is null for a member is null in the context and nothing else is
    ((∀ w : List (RMove m), ract (firstRun n w) = inFirst n (ract w)) ∧ (∀ w : List (RMove n), ract (secondRun m w) = inSecond m (ract w)) ∧
      (∀ X : Formal m, X ∈ nullCont (e : ℝ) T₁ ↔ liftFirst n X ∈ nullCont (e : ℝ) T) ∧
      ∀ X : Formal n, X ∈ nullCont (e : ℝ) T₂ ↔ liftSecond m X ∈ nullCont (e : ℝ) T) ∧
    -- they are one to one, and keep walking back
    (Function.Injective (inFirst (m := m) n) ∧ Function.Injective (inSecond (n := n) m) ∧
      (∀ X : Matrix (Fin m) (Fin m) ℂ, inFirst n Xᴴ = (inFirst n X)ᴴ) ∧ ∀ Y : Matrix (Fin n) (Fin n) ℂ, inSecond m Yᴴ = (inSecond m Y)ᴴ) ∧
    -- 25. commuting: the readouts, and the steps themselves on everything the context holds
    ((∀ (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ), Commute (inFirst n X) (inSecond m Y)) ∧
      ∀ (h : Hold m) (h' : Hold n) (q : Outs (m * n)), (firsts n h).act ((seconds m h').act q) = (seconds m h').act ((firsts n h).act q)) ∧
    -- 26. unital: doing nothing to a member is doing nothing
    (inFirst (m := m) n 1 = 1 ∧ inSecond (n := n) m 1 = 1 ∧ firstRun (m := m) n [] = [] ∧ secondRun (n := n) m [] = []) ∧
    -- 27. orientation-synchronized: one knock of all of either member's rings is one knock of all the context's rings
    ((inFirst n (Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)) = Complex.I • 1 ∧ inSecond m (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = Complex.I • 1) ∧
      firsts n (everyRing m) = everyRing (m * n) ∧ seconds m (everyRing n) = everyRing (m * n)) ∧
    -- 28. generating: as a real algebra, and by actual families of runs, each a run of one member and a run of the other
    (Algebra.adjoin ℝ (Set.range (inFirst (m := m) n) ∪ Set.range (inSecond (n := n) m)) = ⊤ ∧
      ∀ Z : Matrix (Fin (m * n)) (Fin (m * n)) GaussianInt, ∃ S : List (List (RMove (m * n))),
        (∀ s ∈ S, ∃ w w', s = firstRun n w ++ secondRun m w') ∧ runNum S = (4 : ℤ) • Z.map GaussianInt.toComplex) ∧
    -- the runs are allowed, in either order, with the same records and the same bill
    (∀ (a : Outs m) (b : Outs n) (w : List (RMove m)) (w' : List (RMove n)) (t : List (Hold (m * n))),
      let l := holdsOf (firstRun n w) ++ (holdsOf (secondRun m w') ++ t)
      let l' := holdsOf (secondRun m w') ++ (holdsOf (firstRun n w) ++ t)
      let S := marked (doneTo t (across (doneTo (holdsOf w) a) (doneTo (holdsOf w') b)))
      ∃ x : StM M (m * n), x.2 = ∅ ∧ readAgainst (M.outs (m * n) x.1) = across a b ∧
        (∃ y : StM M (m * n), Executes (stepAny M) (testWord l S) x y ∧ drawn (testWord l S) = S) ∧ CtAny M e C (m * n) x ⟨m * n, testWord l S⟩ ∧
        (∃ y : StM M (m * n), Executes (stepAny M) (testWord l' S) x y ∧ drawn (testWord l' S) = S) ∧ CtAny M e C (m * n) x ⟨m * n, testWord l' S⟩ ∧
        resource (m * n) ⟨m * n, testWord l S⟩ = resource (m * n) ⟨m * n, testWord l' S⟩ ∧
        calibration e (m * n) (resource (m * n) ⟨m * n, testWord l S⟩) = e * S.card) ∧
    -- a member's question, asked of a pair, is answered as if it were alone
    ((∀ (L : ℕ) (F : List (Outs m)) (G : List (Outs n)), famNum G ≠ 0 → ∀ S : List (List (RMove m)),
        shareAt (e : ℝ) T L (pairs F G) (S.map (firstRun n)) = shareAt (e : ℝ) T₁ L F S) ∧
      ∀ (L : ℕ) (F : List (Outs m)) (G : List (Outs n)), famNum F ≠ 0 → ∀ S : List (List (RMove n)),
        shareAt (e : ℝ) T L (pairs F G) (S.map (secondRun m)) = shareAt (e : ℝ) T₂ L G S) ∧
    -- and nothing done to the other member changes any answer, on whatever the context holds
    ((∀ (L : ℕ) (Q : List (Outs (m * n))) (S : List (List (RMove m))) (w' : List (RMove n)),
        shareAt (e : ℝ) T L (Q.map (doneTo (holdsOf (secondRun m w')))) (S.map (firstRun n)) = shareAt (e : ℝ) T L Q (S.map (firstRun n))) ∧
      ∀ (L : ℕ) (Q : List (Outs (m * n))) (S : List (List (RMove n))) (w : List (RMove m)),
        shareAt (e : ℝ) T L (Q.map (doneTo (holdsOf (firstRun n w)))) (S.map (secondRun m)) = shareAt (e : ℝ) T L Q (S.map (secondRun m))) := by
  have m1 : 1 ≤ m := by omega
  have n1 : 1 ≤ n := by omega
  have q := the_embeddings_pass_to_the_merged_classes (e : ℝ) (by exact_mod_cast he) m1 n1 T₁ h₁ T₂ h₂ T hT
  refine ⟨⟨fun w => (a_members_run_in_the_context w []).1, fun w => (a_members_run_in_the_context [] w).2, q.1, q.2⟩,
    ⟨inFirst_injective n1, inSecond_injective m1, fun X => map_star _ X, fun Y => map_star _ Y⟩,
    ⟨clause_25_they_commute, the_two_members_steps_go_in_either_order⟩, ⟨map_one _, map_one _, rfl, rfl⟩,
    ⟨clause_27_one_turn, one_knock_of_either_is_one_knock_of_the_context⟩, ⟨clause_28_they_generate, clause_28_by_actual_runs⟩, ?_,
    ⟨fun L F G hG S => one_members_question_is_answered_as_alone (e : ℝ) T₁ h₁ T hT L F G hG S,
      fun L F G hF S => the_other_members_question_is_answered_as_alone (e : ℝ) T hT T₂ h₂ L F hF G S⟩,
    fun L Q S w' => nothing_done_to_the_other_changes_it (e : ℝ) T hT L Q S w',
    fun L Q S w => nothing_done_to_the_first_changes_the_other (e : ℝ) T hT L Q S w⟩
  intro a b w w' t l l' S
  obtain ⟨⟨x, hx, hr⟩, all⟩ := APFBuilder.AnyRule.either_order_is_one_run_of_the_context M e C hC a b w w' t
  exact ⟨x, hx, hr, all x hx hr⟩

end

section

open APFSib.K5OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K3OnTheOccupant

open scoped TensorProduct ComplexOrder Kronecker

variable {k n : ℕ}

/-- **K5 on the rebuilt occupant.** For any made occupant `M`, floor `e` and capacity that covers each context's whole
drawing, any member of `n ≥ 2` rings, and any event `E` of the fragment on it, measured against `N` branches of `L` runs that
do nothing. -/
theorem K5_for_any_rule (M : Made) (e : NNReal) (he : 0 < e) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g) (hn : 2 ≤ n)
    (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) :
    -- the reference: a member of any size `k`, the same size among them, held beside this one in a context of the occupant's own
    -- rings, made from the seat by a run of its own, its steps and this member's going in either order
    (∀ k : ℕ, (∀ (a : Outs k) (b : Outs n), (∃ x : StM M (k * n), x.2 = ∅ ∧ readAgainst (M.outs (k * n) x.1) = across a b) ∧
        ∃ (v : List (RMove k)) (v' : List (RMove n)),
          doneTo (holdsOf (firstRun n v)) (doneTo (holdsOf (secondRun k v')) (fun _ => true)) = across a b) ∧
      ∀ (h : Hold k) (h' : Hold n) (q : Outs (k * n)), (firsts n h).act ((seconds k h').act q) = (seconds k h').act ((firsts n h).act q)) ∧
    -- 29. the same-type corner is the whole tensor product, and tells maps apart, every joint readout being one map's; and one
    -- joint preparation of the context decides, for any map of the member, whether it is positive with every reference
    ((∃ F : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Matrix (Fin (n * n)) (Fin (n * n)) ℂ,
        ∀ X Y, F (X ⊗ₜ Y) = inFirst n X * inSecond n Y) ∧ Function.Injective (choi (n := n)) ∧ Function.Surjective (choi (n := n)) ∧
      ∃ D : Prep (n * n), ∀ Φ : Maps n, (withReference n Φ (density D)).PosSemidef ↔ CompletelyPositive Φ) ∧
    -- 30. local identity extension: the event's own runs, done on the member at every ring of the reference, have the member's
    -- map extended by leaving the reference as it is, and that extension is the only one; if the event returns exactly what was
    -- there, every question of the reference reads as before
    (∀ k : ℕ, actOf N L (besideReference k E) = withReference k (actOf N L E) ∧
      (∀ X Y, withReference k (actOf N L E) (inFirst n X * inSecond k Y) = inFirst n X * inSecond k (actOf N L E Y)) ∧
      (∀ Ψ : Maps (k * n), (∀ X Y, Ψ (inFirst n X * inSecond k Y) = inFirst n X * inSecond k (actOf N L E Y)) →
        Ψ = withReference k (actOf N L E)) ∧
      (backOf N L E = 1 → ∀ Z X, (withReference k (actOf N L E) Z * inFirst n X).trace = (Z * inFirst n X).trace)) ∧
    -- and those runs are allowed runs of the context, whatever it holds, closed by any test, at the test's own bill
    (∀ (k : ℕ) (q : Outs (k * n)), ∀ S ∈ E, ∀ s ∈ S, ∀ t : List (Hold (k * n)), ∀ x : StM M (k * n), x.2 = ∅ →
      readAgainst (M.outs (k * n) x.1) = q → let l := holdsOf (secondRun k s) ++ t; let D := marked (doneTo l q)
        CtAny M e C (k * n) x ⟨k * n, testWord l D⟩ ∧ calibration e (k * n) (resource (k * n) ⟨k * n, testWord l D⟩) = e * D.card) ∧
    -- 31. joint positivity: every positive joint readout stays positive, with every reference; the map is a sum of conjugations
    ((∀ (k : ℕ) (Z : Matrix (Fin (k * n)) (Fin (k * n)) ℂ), Z.PosSemidef → (withReference k (actOf N L E) Z).PosSemidef) ∧
      IsSumOfConjugations (actOf N L E)) ∧
    -- 32. normalization: what the event returns, in whole bills, is the trace of what it makes of the state; it is never more than
    -- was there exactly when the trace never grows, and always just what was there exactly when every trace is kept; and beside a
    -- reference the account is the same
    ((∀ P : Prep n, returnedBy (e : ℝ) (T n) N L E P.1 = (actOf N L E (density P)).trace.re) ∧
      ((∀ P : Prep n, returnedBy (e : ℝ) (T n) N L E P.1 ≤ 1) →
        (∀ Z : Matrix (Fin n) (Fin n) ℂ, Z.PosSemidef → (actOf N L E Z).trace.re ≤ Z.trace.re) ∧
        ∀ (k : ℕ) (P : Prep (k * n)), returnedBy (e : ℝ) (T (k * n)) N L (besideReference k E) P.1 ≤ 1) ∧
      ((∀ P : Prep n, returnedBy (e : ℝ) (T n) N L E P.1 = 1) ↔ ∀ Z, (actOf N L E Z).trace = Z.trace) ∧
      ((∀ P : Prep n, returnedBy (e : ℝ) (T n) N L E P.1 = 1) →
        ∀ (k : ℕ) (P : Prep (k * n)), returnedBy (e : ℝ) (T (k * n)) N L (besideReference k E) P.1 = 1)) := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have acc := the_bills_keep_the_account (e : ℝ) he' (T n) (hT n) N L hN hL E
  have accJ := fun k => the_bills_keep_the_account (e : ℝ) he' (T (k * n)) (hT (k * n)) N L hN hL (besideReference k E)
  refine ⟨fun k => ⟨fun a b => ⟨(APFBuilder.AnyRule.the_runs_are_the_contexts_own M e C hC (across a b) [] []).1, every_pair_is_made_from_the_seat a b⟩,
      the_two_members_steps_go_in_either_order⟩,
    ⟨the_composite_is_the_tensor_product, (the_corner_is_faithful_and_full).1, (the_corner_is_faithful_and_full).2,
      one_joint_preparation_decides (by omega)⟩,
    fun k => ⟨the_event_beside_a_reference N L E, the_extension_leaves_the_reference _, the_extension_is_the_only_one _,
      fun h => the_reference_is_left_as_it_was _ (acc.2.2.2.1 h)⟩,
    fun k q S _ s _ t x hx hr => ((APFBuilder.AnyRule.the_runs_are_the_contexts_own M e C hC q s t).2 x hx hr).2,
    ⟨fun k => (every_event_is_completely_positive N L E).2 k, (every_event_is_completely_positive N L E).1⟩,
    fun P => (what_an_event_returns (e : ℝ) he' (T n) (hT n) N L hN hL E P).1,
    fun h => ⟨acc.2.1 (acc.1.1 h), fun k => (accJ k).1.2 ((the_account_beside_a_reference N L E).2.1 (acc.1.1 h))⟩,
    acc.2.2.1.trans acc.2.2.2,
    fun h k => (accJ k).2.2.1.2 ((the_account_beside_a_reference N L E).2.2 (acc.2.2.1.1 h))⟩

end

section

open APFSib.ClosingOnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Kronecker TensorProduct

variable {m n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- **The closing theorem on the rebuilt occupant.** For any made occupant `M`, floor `e`, capacity that covers each context's
whole drawing, and tests `T`: -/
theorem the_closing_theorem_for_any_rule (M : Made) (e : NNReal) (he : (0 : ℝ) < e) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
    (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) :
    -- every run that the fragment's bills count is there, allowed from the reading it starts at, and pays its own whole bill
    (∀ (n : ℕ) (p o : Outs n) (w : List (RMove n)), let l := holdsOf w ++ T n o; let D := marked (doneTo l p)
      (∃ x : StM M n, x.2 = ∅ ∧ readAgainst (M.outs n x.1) = p) ∧ ∀ x : StM M n, x.2 = ∅ → readAgainst (M.outs n x.1) = p →
        CtAny M e C n x ⟨n, testWord l D⟩ ∧ calibration e n (resource n ⟨n, testWord l D⟩) = e * D.card) ∧
    -- the readout algebra: the closed runs' formal sums, two of them one when no context tells them apart, are the complex matrices
    (∀ n : ℕ, Function.Surjective (mat n) ∧ ∀ X, mat n X = 0 ↔ X ∈ nullCont (e : ℝ) (T n)) ∧
    -- items (i) to (iv) on it: questions are positive contractions, states densities, questions asked together sum to the unit,
    -- and the share of whole bills is the trace rule
    (∀ n : ℕ, APFTarget.ComplexSoundTarget (fragment (n := n) (e : ℝ) he (T n) (hT n)) (Matrix (Fin n) (Fin n) ℂ)) ∧
    -- item (v): two members of one context compose by the whole tensor product, and on a state of each the shares multiply
    (∀ m n : ℕ, (∃ R : APFTarget.CompositeRep (together (e : ℝ) he T hT m n), APFTarget.KTensor R) ∧
      ∀ (q : Question (n := m) (e : ℝ) (T m)) (q' : Question (n := n) (e : ℝ) (T n)) (F : Kept m) (G : Kept n),
        share (e : ℝ) (T (m * n)) (q.N * q'.N) (q.L * q'.L) (eventOfBoth q.E q'.E) (pairsKept F.1 G.1) =
          share (e : ℝ) (T m) q.N q.L q.E F.1 * share (e : ℝ) (T n) q'.N q'.L q'.E G.1) ∧
    -- item (vi): every question's event is completely positive and makes no trace grow, and every change is a channel; and, as
    -- the author ruled the far end, every positive contraction, density and finite measurement, and every unitary turn, is
    -- approached as near as asked
    (∀ n : ℕ, (∀ q : Question (n := n) (e : ℝ) (T n), CompletelyPositive (actOf q.N q.L q.E) ∧
        ∀ Z : Matrix (Fin n) (Fin n) ℂ, Z.PosSemidef → (actOf q.N q.L q.E Z).trace.re ≤ Z.trace.re) ∧
      APFTarget.ProcessRep (sound (n := n) (e : ℝ) he (T n) (hT n)) (changes (e : ℝ) he (T n) (hT n)) ∧
      APFTarget.StrongTargetAsRuled (fragment (n := n) (e : ℝ) he (T n) (hT n)) (changes (e : ℝ) he (T n) (hT n))) ∧
    -- and every channel is approached by changes, on every state at once
    (∀ (n r : ℕ) (K : Fin r → Matrix (Fin n) (Fin n) ℂ), ∑ i, (K i)ᴴ * K i = 1 → ∀ ε : ℝ, 0 < ε → ∃ p : Change (n := n) (e : ℝ) (T n),
      ∀ F : Kept n, ∀ a b, ‖rho (endsKept p.E F.1) a b - (∑ i, K i * rho F.1 * (K i)ᴴ) a b‖ < ε) := by
  refine ⟨fun n p o w => ⟨?_, fun x hx hr => ?_⟩, fun n => ?_, fun n => ?_, fun m n => ⟨the_two_members_compose (e : ℝ) he T hT m n, ?_⟩, fun n => ⟨fun q => ?_, ?_, ?_⟩, fun n r K hK ε hε => ?_⟩
  · obtain ⟨x, hx⟩ := M.every n (place p)
    exact ⟨(x, ∅), rfl, by rw [hx, every_combination_is_held]⟩
  · have h := APFBuilder.AnyRule.the_completed_run M e C hC (holdsOf w ++ T n o) x hx
    rw [hr] at h
    exact h.2
  · have h := the_closed_readout_quotient (e : ℝ) he (T n) (hT n)
    exact ⟨h.1, h.2.1⟩
  · exact ⟨{ R := sound (e : ℝ) he (T n) (hT n), π := AlgHom.id ℝ _, faithful := fun _ _ h => h, effects_in_image := fun q => ⟨_, rfl⟩,
             image_closed_under_i := fun a => ⟨Complex.I • a, rfl⟩ }⟩
  · exact shares_of_each_multiply (e : ℝ) he T hT
  · exact ⟨(every_event_is_completely_positive q.N q.L q.E).2, (the_bills_keep_the_account (e : ℝ) he (T n) (hT n) q.N q.L q.hN q.hL q.E).2.1
      ((the_bills_say (e : ℝ) he (T n) (hT n) q.N q.L q.hN q.hL q.E).1.1 q.most)⟩
  · exact every_change_is_a_channel (e : ℝ) he (T n) (hT n)
  · exact the_far_end_as_ruled (e : ℝ) he (T n) (hT n)
  · exact every_channel_is_approached (e : ℝ) he (T n) (hT n) K hK ε hε

end

end APFBuilder.AddedUp

end

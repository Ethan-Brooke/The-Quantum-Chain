/-
name: APFSib_K4_on_the_rebuilt_occupant_its_four_clauses_together_for_two_members_of_one_context_of_held_rings_read_against_ring_0
title: K4 on the rebuilt occupant: its four clauses together, for two members of one context of held rings read against ring 0
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K4 on the rebuilt occupant, Closet 6467fb5fa, 22 December 2026, on the author's word to him of 12:08, "We got k3. Let's roll on k4!";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. K4_on_the_rebuilt_occupant: for every made occupant, m and n at least 2, and capacity for each context's whole drawing, in the context of m times n
    rings the two members' closed readouts have embeddings that are run, pass to the merged classes, are one to one, keep walking back, commute (25),
    keep doing nothing (26), turn as one with the context (27) and generate it (28); the runs are allowed in either order with the same records and
    bill; a member's question asked of a pair is answered as if it were alone; and nothing done to the other changes any answer.
 2. a_members_loops_are_loops_of_the_context; how_members_are_grouped_does_not_matter, for three.
 3. what_K4_takes_is_met: what it takes is met together.
note: Offered for the Auditor's test. Sib: if "each composite actually used" is read to need two occupants, this rests on P10 as an input, once. No premise
 on two occupants at one place is used. K4 is not marked discharged by this row. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_question_of_one_member_asked_of_a_pair_is_answered_as_if_it_were_alone_and_nothing_done_to_the_other_member_changes_it
import Theorems.Thm_APFSib_two_members_that_commute_and_generate_a_context_leave_one_sign_each_the_mirror_meets_all_but_the_shared_turn_and_a_change_over_shuts_it_out
import Theorems.Thm_APFSib_the_loops_are_a_group_told_apart_by_completed_scores_and_the_common_turns_they_make_come_as_near_as_wanted_to_the_whole_circle_which_single_runs_do_not
import Theorems.Thm_APFSib_a_loop_is_a_family_that_its_walk_back_undoes_to_every_completed_score_and_loops_done_one_after_another_or_walked_back_are_loops
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_its_clauses_together_in_one_statement_and_all_that_it_takes_is_met_together
import Definitions.Def_APFSib_WhatTheContextHoldsAtOneRingOfTheFirstMember
import Definitions.Def_APFSib_TwoMembersThatCommuteAndGenerateAContextTheSecondMemberReadTheOtherWayRoundAndTheTwoChangedOver
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes

set_option autoImplicit false

namespace APFSib.K4OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K3OnTheOccupant

variable {m n : ℕ}

/-- **26. Each member's loops are loops of the context,** and each turns that member as it did, the other staying as it is.
So K3's circle of either member goes, turn for turn, into the context's loops. -/
theorem a_members_loops_are_loops_of_the_context (L : ℕ) (S : List (List (RMove m))) (S' : List (List (RMove n))) :
    (LoopNum L S → LoopNum L (S.map (firstRun n)) ∧ turnOf L (S.map (firstRun n)) = inFirst n (turnOf L S)) ∧
      (LoopNum L S' → LoopNum L (S'.map (secondRun m)) ∧ turnOf L (S'.map (secondRun m)) = inSecond m (turnOf L S')) := by
  constructor <;> rintro ⟨l, h⟩ <;> refine ⟨⟨l, ?_⟩, ?_⟩
  · rw [(runNum_lift S S').1, ← star_eq_conjTranspose, ← map_star, ← map_mul, star_eq_conjTranspose, h, ← Complex.coe_smul, map_smul, map_one,
      Complex.coe_smul]
  · rw [turnOf, turnOf, (runNum_lift S S').1, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  · rw [(runNum_lift S S').2, ← star_eq_conjTranspose, ← map_star, ← map_mul, star_eq_conjTranspose, h, ← Complex.coe_smul, map_smul, map_one,
      Complex.coe_smul]
  · rw [turnOf, turnOf, (runNum_lift S S').2, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]

/-- **27. Three members, and how they are grouped does not matter.** The first at the second at the third is the same ring
of the same context whichever two are taken together first, and three readings carried across one another are one reading.
So the clauses, which hold at every size, may be used again and again, and every member's quarter turn is the one turn. -/
theorem how_members_are_grouped_does_not_matter {k : ℕ} (a : Outs m) (b : Outs n) (c : Outs k) :
    (∀ i j l, Fin.cast (Nat.mul_assoc m n k) (ringAt (ringAt (i, j), l)) = ringAt (i, ringAt (j, l))) ∧
      (∀ i j l, phases (across (across a b) c) (ringAt (ringAt (i, j), l)) = phases (across a (across b c)) (ringAt (i, ringAt (j, l)))) ∧
      (inFirst k (inFirst n (Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ))) = Complex.I • 1 ∧
        inFirst k (inSecond m (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) = Complex.I • 1 ∧
        inSecond (m * n) (Complex.I • (1 : Matrix (Fin k) (Fin k) ℂ)) = Complex.I • 1) := by
  refine ⟨fun i j l => Fin.ext ?_, fun i j l => ?_, ?_, ?_, clause_27_one_turn.2⟩
  · simp [finProdFinEquiv_apply_val]; ring
  · simp only [a_pair_reads_the_product]; ring
  · rw [clause_27_one_turn.1, clause_27_one_turn.1]
  · rw [clause_27_one_turn.2, clause_27_one_turn.1]

/-- **K4 on the rebuilt occupant.** For any made occupant `M`, floor `e` and capacity that covers each context's whole
drawing, and any `m, n ≥ 2`: in the context of `m * n` rings the two members' closed readout algebras have embeddings that
are run, commute, start from nothing, turn as one with the context, and generate it. -/
theorem K4_on_the_rebuilt_occupant (M : Made) (e : NNReal) (he : 0 < e) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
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
        (∃ y : StM M (m * n), Executes (stepM M) (testWord l S) x y ∧ y.2 = S) ∧ CtM M e C (m * n) x ⟨m * n, testWord l S⟩ ∧
        (∃ y : StM M (m * n), Executes (stepM M) (testWord l' S) x y ∧ y.2 = S) ∧ CtM M e C (m * n) x ⟨m * n, testWord l' S⟩ ∧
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
  obtain ⟨⟨x, hx, hr⟩, all⟩ := either_order_is_one_run_of_the_context M e C hC a b w w' t
  exact ⟨x, hx, hr, all x hx hr⟩

/-- **What it takes is met together:** there is a made occupant, a floor, a capacity and tests for every size. -/
theorem what_K4_takes_is_met (m n : ℕ) : ∃ (_ : Made) (e : NNReal) (C : ℕ → NNReal), 0 < e ∧ (∀ g, e * (2 * g : ℕ) ≤ C g) ∧
    (∃ T₁ : Outs m → List (Hold m), ∀ o, Tests (T₁ o) o) ∧ (∃ T₂ : Outs n → List (Hold n), ∀ o, Tests (T₂ o) o) ∧
    ∃ T : Outs (m * n) → List (Hold (m * n)), ∀ o, Tests (T o) o := by
  obtain ⟨M, e, C, _, _, he, hC, _⟩ := what_it_takes_is_met (n := m)
  exact ⟨M, e, C, he, hC, ⟨fun o => [toSeat o], every_reading_has_a_test⟩, ⟨fun o => [toSeat o], every_reading_has_a_test⟩,
    ⟨fun o => [toSeat o], every_reading_has_a_test⟩⟩

end APFSib.K4OnTheOccupant

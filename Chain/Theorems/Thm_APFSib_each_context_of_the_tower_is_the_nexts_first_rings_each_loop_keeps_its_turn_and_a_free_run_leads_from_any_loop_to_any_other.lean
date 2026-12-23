/-
name: APFSib_each_context_of_the_tower_is_the_nexts_first_rings_each_loop_keeps_its_turn_and_a_free_run_leads_from_any_loop_to_any_other
title: Each context of the tower is the next's first rings, each loop keeps its turn, and a free run leads from any loop to any other
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, one context made finer, Closet 41e7d450f, 22 December 2026, on the author's "Yes" to him of 11:51, to proving the copying step;
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. each_loop_keeps_its_turn, each_context_is_held_in_the_next, each_test_is_held_in_the_next.
 2. the_way_is_run_for_nothing: in each context a run leads from any loop's end to any other's, coarser or finer; it is allowed, keeps no record and
    costs nothing. going_by_a_third_is_going_direct: exactly. each_way_is_held_in_the_next.
 3. the_finer_test_keeps_the_coarser_records, by the same names, and on those rings no other. the_bill_is_the_same_for_each_copy: the bill, and the
    whole bill, go by the number of copies, so the share paid is the same in every context.
note: The way from a coarser loop to a finer is a run of one context that holds both. It is not the inclusion of one context in the next. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ALoopRunInAContextOfTheTowerTheWayBetweenTwoLoopsThereAndACompletedTestWithItsRecords
import Theorems.Thm_APFSib_a_copied_loop_turns_the_same_and_each_context_of_the_tower_has_room_for_whole_copies_of_every_loop_met_so_far
import Theorems.Thm_APFSib_a_wider_context_holds_a_narrower_one_the_same_words_can_follow_with_the_same_records_and_bills_and_carried_twice_is_carried_once
import Theorems.Thm_APFSib_K3_with_the_circle_exact_on_the_rebuilt_occupant_the_settled_families_of_loops_of_one_ring_are_SO2_and_the_other_clauses_together
import Theorems.Thm_APFSib_every_turn_of_one_ring_is_where_some_family_settles_and_for_one_ring_turned_alone_what_counts_as_nothing_is_what_no_completed_score_sees
import Theorems.Thm_APFSib_with_ring_0_turned_by_one_turn_and_the_rings_read_by_another_no_completed_score_sees_it_exactly_when_the_two_turns_are_one
import Theorems.Thm_APFSib_the_settled_families_are_told_apart_by_where_their_completed_scores_settle_and_every_unitary_turn_is_one
import Theorems.Thm_APFSib_turns_of_one_ring_that_leave_the_others_compose_and_are_undone_by_the_same_ring_turned_back
import Theorems.Thm_APFSib_a_loop_is_one_closed_run_of_a_context_with_rings_for_each_member_and_that_run_walked_back_is_the_loop_walked_back
import Theorems.Thm_APFSib_a_family_of_loops_settles_in_every_completed_score_exactly_when_what_it_does_settles_and_then_at_a_unitary_turn
import Theorems.Thm_APFSib_a_family_of_at_most_two_N_squared_runs_comes_as_near_as_two_over_N_to_every_turn_and_no_family_of_M_runs_turns_a_ring_by_less_than_the_root_of_two_over_M
import Definitions.Def_APFSib_TheEffectiveGroupOfOneRingAndOfOneRingTurnedAloneAsTheRotationsOfARealPair
import Definitions.Def_APFSib_TheTurnASettledFamilyGivesOneRingAndTheSettledFamiliesAsTheUnitaryGroupOfTheRings
import Definitions.Def_APFSib_TheSettledFamiliesWhoseLoopsTurnOneRingAndLeaveTheOthers
import Definitions.Def_APFSib_TheGroupOfSettledFamiliesWhereTheySettleThoseThatKeepOneRingThoseThatTurnOneRingAloneAndRingZeroTurnedWithTheRest
import Definitions.Def_APFSib_TheTableOfATurnsCompletedScoresAFamilyOfLoopsThatSettlesAndReadingsHeldSideBySide
import Definitions.Def_APFSib_TheTurnWhoseHalfHasAGivenSlopeAndTheMovesOfAContextCanBeListed

set_option autoImplicit false

namespace APFSib.OneContextMadeFiner

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant

variable {n : ℕ}

variable (S : ℕ → List (List (RMove n))) (pos : ∀ i, 1 ≤ (S i).length)

theorem stage_does {i k : ℕ} (h : i ≤ k) (q : Outs (rings n (size S k))) :
    doneTo (holdsOf (stage S i k)) q = doneTo (heldIn holdsOf (copies (times' S i k) (S i)) (size S k) (fills S h)) q := by
  rw [stage, dif_pos h, inOne_does]

/-- **3. What each loop does in each context** is its own turn, whatever the context's size. -/
theorem each_loop_keeps_its_turn {i k : ℕ} (h : i ≤ k) (L : ℕ) (hL : LoopNum L (S i)) (p : Outs n) :
    famNum (members (size S k) (doneTo (holdsOf (stage S i k)) (many p (size S k)))) =
      ((times' S i k * L : ℕ) : ℝ) • (turnOf L (S i) *ᵥ phases p) := by
  have l0 : (L : ℝ) ≠ 0 := by have := hL.1; exact_mod_cast (show L ≠ 0 by omega)
  have ends : (copies (times' S i k) (S i)).map (fun w => doneTo (holdsOf w) p) = endsAfter (copies (times' S i k) (S i)) [p] := by
    rw [endsAfter]; exact (one_each _ _).symm
  rw [stage_does S h, on_one_preparation, ends, endsAfter_num, copies_num, turnOf, smul_mulVec, smul_mulVec, smul_smul,
    show famNum [p] = phases p by simp [famNum]]
  congr 1; push_cast; field_simp

/-- **4. Each context is the next one's first rings,** and there each loop does what it did. -/
theorem each_context_is_held_in_the_next (pos : ∀ i, 1 ≤ (S i).length) {i k : ℕ} (h : i ≤ k) (q : Outs (rings n (size S (k + 1)))) :
    only (first (size_grows S pos k).le) (doneTo (holdsOf (stage S i (k + 1))) q) =
      doneTo (holdsOf (stage S i k)) (only (first (size_grows S pos k).le) q) := by
  rw [stage_does S h, stage_does S (Nat.le_succ_of_le h)]
  exact held_in_the_first _ _ _ _ _ _ (the_first_copies S pos h) q

theorem each_test_is_held_in_the_next (pos : ∀ i, 1 ≤ (S i).length) (T : Outs n → List (Hold n)) (o : Outs n) {i k : ℕ} (h : i ≤ k)
    (q : Outs (rings n (size S (k + 1)))) :
    only (first (size_grows S pos k).le) (doneTo (tested S T o i (k + 1)) q) =
      doneTo (tested S T o i k) (only (first (size_grows S pos k).le) q) := by
  rw [tested, tested, dif_pos h, dif_pos (Nat.le_succ_of_le h)]
  exact held_in_the_first _ _ _ _ _ _ (the_first_copies S pos h) q

theorem one_after_another {g : ℕ} (w w' : List (RMove g)) (q : Outs g) : doneTo (holdsOf (w' ++ w)) q = doneTo (holdsOf w') (doneTo (holdsOf w) q) := by
  apply phases_tell_all
  rw [a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, ract_app, mulVec_mulVec]

/-- It leads there, whatever was prepared. -/
theorem the_way_leads_there (i j k : ℕ) (q : Outs (rings n (size S k))) :
    doneTo (holdsOf (way S i j k)) (doneTo (holdsOf (stage S i k)) q) = doneTo (holdsOf (stage S j k)) q := by
  rw [way, one_after_another, (walk_back_undoes _ _).1]

/-- **5. Going by a third is going direct,** exactly, on every reading. -/
theorem going_by_a_third_is_going_direct (i j l k : ℕ) (q : Outs (rings n (size S k))) :
    doneTo (holdsOf (way S j l k)) (doneTo (holdsOf (way S i j k)) q) = doneTo (holdsOf (way S i l k)) q := by
  rw [way, way, way, one_after_another, one_after_another, one_after_another, (walk_back_undoes _ _).1]

/-- And the way in one context is the next one's way, on its first rings. -/
theorem each_way_is_held_in_the_next (pos : ∀ i, 1 ≤ (S i).length) {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) (q : Outs (rings n (size S (k + 1)))) :
    only (first (size_grows S pos k).le) (doneTo (holdsOf (way S i j (k + 1))) q) =
      doneTo (holdsOf (way S i j k)) (only (first (size_grows S pos k).le) q) := by
  rw [way, way, one_after_another, one_after_another, each_context_is_held_in_the_next S pos hj]
  congr 1
  have a := each_context_is_held_in_the_next S pos hi (doneTo (holdsOf (rwalkBack (stage S i (k + 1)))) q)
  rw [(walk_back_undoes _ _).2] at a
  rw [a, (walk_back_undoes _ _).1]

/-- **6. On the occupant.** From any state at loop `i`'s end, with no record kept, the way runs to loop `j`'s end. It keeps no
record, it costs nothing, and it is among what can follow. -/
theorem the_way_is_run_for_nothing (m : Made) (e : NNReal) (C : ℕ → NNReal) (i j k : ℕ) (q : Outs (rings n (size S k)))
    (x : StM m (rings n (size S k))) (hx : x.2 = ∅) (hr : readAgainst (m.outs _ x.1) = doneTo (holdsOf (stage S i k)) q) :
    ∃ y : StM m (rings n (size S k)), y.2 = ∅ ∧ readAgainst (m.outs _ y.1) = doneTo (holdsOf (stage S j k)) q ∧
      Executes (stepM m) (after (holdsOf (way S i j k)) (Word.nil _)) x y ∧
      CtM m e C _ x ⟨_, after (holdsOf (way S i j k)) (Word.nil _)⟩ ∧
      calibration e (rings n (size S k)) (resource _ ⟨_, after (holdsOf (way S i j k)) (Word.nil _)⟩) = 0 := by
  obtain ⟨z, h1, h2, h3⟩ := holds_run m (holdsOf (way S i j k)) x hx
  have b : calibration e (rings n (size S k)) (resource _ ⟨_, after (holdsOf (way S i j k)) (Word.nil (rings n (size S k)))⟩) = 0 := by
    rw [bill, after_draws]; simp [drawn]
  exact ⟨z, h1, by rw [h2, hr, the_way_leads_there], h3 _ z rfl, ⟨⟨z, h3 _ z rfl⟩, by rw [b]; exact bot_le⟩, b⟩

/-- **7. The finer test keeps every record the coarser kept, by the same name;** and on the coarser context's rings it keeps
no other. -/
theorem the_finer_test_keeps_the_coarser_records (pos : ∀ i, 1 ≤ (S i).length) (T : Outs n → List (Hold n)) (o p : Outs n) {i k : ℕ} (h : i ≤ k) :
    (∀ x, via (first (size_grows S pos k).le) x ∈ kept_at S T o p i (k + 1) ↔ x ∈ kept_at S T o p i k) ∧
      resource _ (test_at S T o p i k) ⊆ resource _ (test_at S T o p i (k + 1)) := by
  have key : ∀ x, via (first (size_grows S pos k).le) x ∈ kept_at S T o p i (k + 1) ↔ x ∈ kept_at S T o p i k := by
    intro x
    have a := congrFun (each_test_is_held_in_the_next S pos T o h (many p (size S (k + 1)))) x
    rw [first_many] at a
    simp only [kept_at, marked, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_eq (congrArg (· = true) a)
  refine ⟨key, ?_⟩
  unfold resource
  rw [kept_is_drawn, kept_is_drawn, test_at, test_at, testWord_draws, testWord_draws]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  exact Finset.mem_image.2 ⟨_, (key x).2 hx, rfl⟩

/-- **8. Its bill is the loop's own bill, once for each copy;** and so is the whole bill of its context. So the share of the
whole that is paid is the same in every context. -/
theorem the_bill_is_the_same_for_each_copy (T : Outs n → List (Hold n)) (e : NNReal) (o p : Outs n) {i k : ℕ} (h : i ≤ k) :
    calibration e (rings n (size S k)) (resource _ (test_at S T o p i k)) =
        (times' S i k : NNReal) * (e * (((S i).map fun w => (marked (doneTo (holdsOf w ++ T o) p)).card).sum : ℕ)) ∧
      calibration e (rings n (size S k)) (resource _ (whole (rings n (size S k))).val) = (times' S i k : NNReal) * (e * (2 * ((S i).length * n) : ℕ)) := by
  have flat : ∀ (c : ℕ) (g : List (RMove n) → ℕ), ((copies c (S i)).map g).sum = c * ((S i).map g).sum := by
    intro c g
    induction c with
    | zero => simp [copies]
    | succ c ih => rw [Nat.add_comm, copies_add, List.map_append, List.sum_append, ih, Nat.add_mul, one_mul]; simp [copies]
  constructor
  · rw [bill]
    show e * ((drawn (testWord (tested S T o i k) (kept_at S T o p i k))).card : NNReal) = _
    rw [testWord_draws, kept_at, marked_members, tested, dif_pos h, on_one_preparation, List.map_map,
      show ((fun z : Outs n => (marked z).card) ∘ fun w => doneTo (holdsOf w ++ T o) p) = fun w => (marked (doneTo (holdsOf w ++ T o) p)).card from rfl,
      flat]
    push_cast; ring
  · rw [the_whole_reading_costs_two_epsilon_a_ring, rings_eq]
    have a : size S k = times' S i k * (S i).length := (Nat.div_mul_cancel (fits S h)).symm
    rw [a]; push_cast; ring

end APFSib.OneContextMadeFiner

/-
name: APFSib_a_copied_loop_turns_the_same_and_each_context_of_the_tower_has_room_for_whole_copies_of_every_loop_met_so_far
title: A copied loop turns the same, and each context of the tower has room for whole copies of every loop met so far
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, one context made finer, Closet 41e7d450f, 22 December 2026, on the author's "Yes" to him of 11:51, to proving the copying step;
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. first_members, first_many, held_in_the_first: the larger context's families are the smaller's, on its first rings.
 2. copies_copies, a_copied_loop_turns_the_same: copying by j and then by k is copying by k j; and a copied loop is a loop of the same turn.
 3. size_grows, fits, fills, the_first_copies: each context is larger than the last, and holds each loop met so far a whole number of times.
note: The sizes are enough and are not said to be the least. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheFirstRingsOfALargerContextAFamilyHeldInOneContextAndTheSizeOfEachContextOfTheTower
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

theorem first_members : ∀ {N N' : ℕ} (h : N ≤ N') (q : Outs (rings n N')), members N (only (first h) q) = (members N' q).take N
  | 0, _, _, _ => by simp [members]
  | N + 1, 0, h, _ => absurd h (by omega)
  | N + 1, N' + 1, h, q => by
      have h' : N ≤ N' := Nat.le_of_succ_le_succ h
      show _ :: members N _ = List.take (N + 1) (_ :: members N' _)
      rw [List.take_succ_cons, ← first_members h']
      rfl

theorem first_many {N N' : ℕ} (h : N ≤ N') (p : Outs n) : only (first h) (many p N') = many p N := by
  apply members_tell_all
  rw [first_members, members_many, members_many, List.take_replicate, min_eq_left h]

theorem members_length : ∀ (N : ℕ) (q : Outs (rings n N)), (members N q).length = N
  | 0, _ => rfl
  | N + 1, q => by show (members N _).length + 1 = N + 1; rw [members_length N]

theorem marked_members : ∀ (N : ℕ) (q : Outs (rings n N)), (marked q).card = ((members N q).map fun z => (marked z).card).sum
  | 0, q => by
      rw [show members 0 q = [] from rfl, List.map_nil, List.sum_nil, Finset.card_eq_zero]
      exact Finset.eq_empty_of_forall_notMem fun x _ => x.1.elim0
  | N + 1, q => by
      have b := beside_parts N q
      calc (marked q).card = (marked (beside (a := n) (b := rings n N) (fun x => q (Fin.castAdd (rings n N) x.1, x.2)) fun x => q (Fin.natAdd n x.1, x.2))).card :=
            congrArg (fun z : Outs (rings n (N + 1)) => (marked z).card) b
        _ = _ := by rw [marked_beside, marked_members N]; rfl

theorem heldIn_members (f : List (RMove n) → List (Hold n)) (S : List (List (RMove n))) (N : ℕ) (h : S.length = N) (q : Outs (rings n N)) :
    members N (doneTo (heldIn f S N h) q) = List.zipWith (fun w p => doneTo (f w) p) S (members N q) := by
  subst h; exact side_runs_members f S q

/-- **1. The larger context's families are the smaller's, on its first rings.** -/
theorem held_in_the_first {N N' : ℕ} (hN : N ≤ N') (f : List (RMove n) → List (Hold n)) (S S' : List (List (RMove n)))
    (h : S.length = N) (h' : S'.length = N') (t : S'.take N = S) (q : Outs (rings n N')) :
    only (first hN) (doneTo (heldIn f S' N' h') q) = doneTo (heldIn f S N h) (only (first hN) q) := by
  apply members_tell_all
  rw [first_members, heldIn_members, heldIn_members, first_members, List.take_zipWith, t]

theorem inOne_does (S : List (List (RMove n))) (N : ℕ) (h : S.length = N) (q : Outs (rings n N)) :
    doneTo (holdsOf (inOne S N h)) q = doneTo (heldIn holdsOf S N h) q := (holds_are_a_run (heldIn holdsOf S N h)).choose_spec q

theorem on_one_preparation (f : List (RMove n) → List (Hold n)) (S : List (List (RMove n))) (N : ℕ) (h : S.length = N) (p : Outs n) :
    members N (doneTo (heldIn f S N h) (many p N)) = S.map fun w => doneTo (f w) p := by
  rw [heldIn_members, members_many]
  subst h
  induction S with
  | nil => rfl
  | cons w S ih => rw [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, ih, List.map_cons]

theorem copies_length (k : ℕ) (S : List (List (RMove n))) : (copies k S).length = k * S.length := by
  simp [copies]

theorem copies_add (k j : ℕ) (S : List (List (RMove n))) : copies (k + j) S = copies k S ++ copies j S := by
  rw [copies, List.replicate_add, List.flatten_append]; rfl

/-- **2. Copying by `j` and then by `k` is copying by `k j`.** -/
theorem copies_copies (k j : ℕ) (S : List (List (RMove n))) : copies k (copies j S) = copies (k * j) S := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
      rw [Nat.add_comm k 1, copies_add, ih, Nat.add_mul, one_mul, copies_add]
      simp [copies]

theorem copies_take (k j : ℕ) (h : k ≤ j) (S : List (List (RMove n))) : (copies j S).take (k * S.length) = copies k S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [copies_add, List.take_left' (copies_length k S)]

/-- Copied, a loop is a loop, and its turn is the same turn. -/
theorem a_copied_loop_turns_the_same (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (S : List (List (RMove n))) (h : LoopNum L S) :
    LoopNum (k * L) (copies k S) ∧ turnOf (k * L) (copies k S) = turnOf L S := by
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨⟨Nat.mul_pos hk h.1, ?_⟩, ?_⟩
  · rw [copies_num, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, h.2, smul_smul, smul_smul]
    congr 1; push_cast; ring
  · rw [turnOf, turnOf, copies_num, smul_smul]
    congr 1; push_cast; field_simp

theorem a_loop_has_a_member (hn : 1 ≤ n) (L : ℕ) (S : List (List (RMove n))) (h : LoopNum L S) : 1 ≤ S.length := by
  rcases S with _ | ⟨w, S⟩
  · have a := congrFun (congrFun h.2 ⟨0, hn⟩) ⟨0, hn⟩
    have l0 : (L : ℝ) ≠ 0 := by have := h.1; exact_mod_cast (show L ≠ 0 by omega)
    have b : ((L : ℝ) * L) = 0 := by
      have : (0 : ℂ) = ((L : ℝ) * L : ℝ) := by simpa [runNum, Matrix.smul_apply] using a
      exact_mod_cast this.symm
    exact absurd (mul_self_eq_zero.1 b) l0
  · simp

variable (S : ℕ → List (List (RMove n))) (pos : ∀ i, 1 ≤ (S i).length)

include pos in
theorem size_pos : ∀ k, 1 ≤ size S k
  | 0 => pos 0
  | k + 1 => Nat.mul_pos (Nat.mul_pos two_pos (pos _)) (size_pos k)

include pos in
theorem size_grows (k : ℕ) : size S k < size S (k + 1) := by
  have a := size_pos S pos k; have b := pos (k + 1)
  show size S k < 2 * (S (k + 1)).length * size S k
  nlinarith

theorem fits : ∀ {i k : ℕ}, i ≤ k → (S i).length ∣ size S k
  | i, 0, h => by obtain rfl : i = 0 := by omega
                  exact dvd_rfl
  | i, k + 1, h => by
      rcases Nat.lt_or_ge i (k + 1) with a | a
      · exact Dvd.dvd.mul_left (fits (by omega)) _
      · obtain rfl : i = k + 1 := by omega
        exact Dvd.dvd.mul_right (Dvd.intro_left 2 rfl) _

theorem fills {i k : ℕ} (h : i ≤ k) : (copies (times' S i k) (S i)).length = size S k := by
  rw [copies_length, times', Nat.div_mul_cancel (fits S h)]

include pos in
theorem times_pos {i k : ℕ} (h : i ≤ k) : 1 ≤ times' S i k :=
  Nat.div_pos (Nat.le_of_dvd (size_pos S pos k) (fits S h)) (pos i)

theorem the_first_copies (pos : ∀ i, 1 ≤ (S i).length) {i k : ℕ} (h : i ≤ k) :
    (copies (times' S i (k + 1)) (S i)).take (size S k) = copies (times' S i k) (S i) := by
  have a : size S k = times' S i k * (S i).length := (Nat.div_mul_cancel (fits S h)).symm
  rw [a]
  exact copies_take _ _ (Nat.div_le_div_right (size_grows S pos k).le) _

end APFSib.OneContextMadeFiner

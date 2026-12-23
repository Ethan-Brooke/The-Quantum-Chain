/-
name: APFSib_a_loop_is_one_closed_run_of_a_context_with_rings_for_each_member_and_that_run_walked_back_is_the_loop_walked_back
title: A loop is one closed run of a context with rings for each member, and that run walked back is the loop walked back
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 with the circle exact, Closet 9f074a614, 22 December 2026, on the author's word to him of 11:17, "Let's strengthen the weak spots, esp circle";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. a_loop_is_one_closed_run: hold what is prepared once for each member, side by side. One run of that context, the same for every preparation, keeps no
    record and ends in the loop's ends, read as one family. Walked back it does the loop walked back. There and back, either way about, is the same
    object.
 2. The other statements are of readings held side by side, runs done each on its own rings, and a run and its walk back.
note: Nothing is merged in the doing of the loop. Its reading is merged, by record 252. The bound name of a matrix is written Un, as the gate asks. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTableOfATurnsCompletedScoresAFamilyOfLoopsThatSettlesAndReadingsHeldSideBySide
import Theorems.Thm_APFSib_a_family_of_loops_settles_in_every_completed_score_exactly_when_what_it_does_settles_and_then_at_a_unitary_turn
import Theorems.Thm_APFSib_K3_on_the_rebuilt_occupant_its_clauses_together_on_the_fragment_of_K1_and_K2_with_the_circle_read_to_any_fineness_as_a_closure
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers
import Definitions.Def_APFSib_CayleysTurnOfAMatrixAndTheSetOfTurnsThatLoopsMake
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

theorem members_beside (k : ℕ) (p : Outs n) (q : Outs (rings n k)) :
    members (k + 1) (beside p q : Outs (rings n (k + 1))) = p :: members k q := by
  simp [members, beside, -Fin.natAdd_eq_addNat]

theorem beside_parts (k : ℕ) (q : Outs (rings n (k + 1))) :
    q = beside (fun x => q (Fin.castAdd (rings n k) x.1, x.2)) (fun x => q (Fin.natAdd n x.1, x.2)) := by
  funext x; obtain ⟨r, y⟩ := x
  refine Fin.addCases (m := n) (n := rings n k) (motive := fun r => q (r, y) = beside (a := n) (b := rings n k) _ _ (r, y)) (fun i => ?_) (fun i => ?_) r <;>
    simp [beside, -Fin.natAdd_eq_addNat]

theorem members_tell_all : ∀ (k : ℕ) (q q' : Outs (rings n k)), members k q = members k q' → q = q'
  | 0, q, q', _ => by funext x; exact x.1.elim0
  | k + 1, q, q', h => by
      simp only [members, List.cons.injEq] at h
      rw [beside_parts k q, beside_parts k q', h.1, members_tell_all k _ _ h.2]

theorem members_many (p : Outs n) (k : ℕ) : members k (many p k) = List.replicate k p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [many, members_beside, ih]; rfl

theorem side_runs_members (f : List (RMove n) → List (Hold n)) : ∀ (S : List (List (RMove n))) (q : Outs (rings n S.length)),
    members S.length (doneTo (sideRuns f S) q) = List.zipWith (fun w p => doneTo (f w) p) S (members S.length q)
  | [], _ => rfl
  | w :: S, q => by
      have b := beside_parts S.length q
      have d : ∀ (p : Outs n) (q' : Outs (rings n S.length)),
          doneTo ((f w).map (left (rings n S.length)) ++ (sideRuns f S).map (right n)) (beside p q') =
            beside (doneTo (f w) p) (doneTo (sideRuns f S) q') := by
        intro p q'; rw [doneTo_append, left_run, right_run]
      exact (congrArg (members (S.length + 1)) ((congrArg (doneTo (sideRuns f (w :: S))) b).trans (d _ _))).trans
        ((members_beside _ _ _).trans (congrArg _ (side_runs_members f S _)))

theorem one_each (S : List (List (RMove n))) (g : List (RMove n) → Outs n) : (S.flatMap fun w => [g w]) = S.map g := by
  induction S with
  | nil => rfl
  | cons w S ih => rw [List.flatMap_cons, ih]; rfl

theorem holds_are_a_run {k : ℕ} (l : List (Hold k)) : ∃ W : List (RMove k), ∀ o, doneTo (holdsOf W) o = doneTo l o := by
  induction l with
  | nil => exact ⟨[], fun _ => rfl⟩
  | cons h l ih =>
      obtain ⟨W, hW⟩ := ih
      obtain ⟨w, hw⟩ := every_hold_is_a_run h
      refine ⟨W ++ w, fun o => ?_⟩
      show _ = doneTo l (h.act o)
      rw [← hW, ← hw]
      apply phases_tell_all
      rw [a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, ract_app, mulVec_mulVec]

theorem walk_back_undoes {k : ℕ} (w : List (RMove k)) (o : Outs k) :
    doneTo (holdsOf (rwalkBack w)) (doneTo (holdsOf w) o) = o ∧ doneTo (holdsOf w) (doneTo (holdsOf (rwalkBack w)) o) = o := by
  have u := ract_unitary w
  constructor <;> apply phases_tell_all <;>
    rw [a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, ract_back, mulVec_mulVec]
  · rw [u, one_mulVec]
  · rw [mul_eq_one_comm.1 u, one_mulVec]

theorem each_walked_back_and_done (S : List (List (RMove n))) (Z : List (Outs n)) (len : Z.length = S.length) :
    List.zipWith (fun w p => doneTo (holdsOf w) p) S (List.zipWith (fun w p => doneTo (holdsOf (rwalkBack w)) p) S Z) = Z := by
  induction S generalizing Z with
  | nil => cases Z with
    | nil => rfl
    | cons _ _ => simp at len
  | cons w S ih =>
      cases Z with
      | nil => simp at len
      | cons z Z =>
          simp only [List.zipWith_cons_cons, (walk_back_undoes w z).2]
          rw [ih Z (by simpa using len)]

/-- **1. A loop is one closed run.** Hold what is prepared once for each member, side by side in one context. There is one run
of that context, the same for every preparation, that keeps no record and whose ends, read as one family, are the loop's: its
reference times the turn. Walk that one run back and the ends are those of the loop walked back. And there and back, either
way about, is the very same object. So nothing is merged in the doing of a loop. Only its reading is merged. -/
theorem a_loop_is_one_closed_run (m : Made) (e : NNReal) (C : ℕ → NNReal) (L : ℕ) (S : List (List (RMove n))) (h : LoopNum L S) :
    ∃ W : List (RMove (rings n S.length)),
      (∀ p : Outs n, members S.length (doneTo (holdsOf W) (many p S.length)) = endsAfter S [p] ∧
        famNum (members S.length (doneTo (holdsOf W) (many p S.length))) = (L : ℝ) • (turnOf L S *ᵥ phases p)) ∧
      (∀ p : Outs n, members S.length (doneTo (holdsOf (rwalkBack W)) (many p S.length)) = endsAfter (back S) [p] ∧
        famNum (members S.length (doneTo (holdsOf (rwalkBack W)) (many p S.length))) = (L : ℝ) • ((turnOf L S)ᴴ *ᵥ phases p)) ∧
      ∀ x : StM m (rings n S.length), x.2 = ∅ → ∀ l ∈ [W ++ rwalkBack W, rwalkBack W ++ W], ∃ y : StM m (rings n S.length),
        Executes (stepM m) (after (holdsOf l) (Word.nil _)) x y ∧ y.2 = ∅ ∧ drawn (after (holdsOf l) (Word.nil (rings n S.length))) = ∅ ∧
          APFB01.physicalClass (CtM m e C _) y = APFB01.physicalClass (CtM m e C _) x := by
  have l0 : (L : ℝ) ≠ 0 := by have := h.1; exact_mod_cast (show L ≠ 0 by omega)
  obtain ⟨W, hW⟩ := holds_are_a_run (sideRuns holdsOf S)
  have zip : ∀ (f : List (RMove n) → List (Hold n)) (S : List (List (RMove n))) (p : Outs n),
      List.zipWith (fun w p => doneTo (f w) p) S (List.replicate S.length p) = S.map fun w => doneTo (f w) p := by
    intro f S p
    induction S with
    | nil => rfl
    | cons w S ih => simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons, ih]
  have ends1 : ∀ p : Outs n, members S.length (doneTo (holdsOf W) (many p S.length)) = endsAfter S [p] := by
    intro p
    rw [hW, side_runs_members, members_many, zip]
    exact (one_each S _).symm
  have bk : ∀ q, doneTo (holdsOf (rwalkBack W)) q = doneTo (sideRuns (fun w => holdsOf (rwalkBack w)) S) q := by
    intro q
    have r : doneTo (sideRuns holdsOf S) (doneTo (sideRuns (fun w => holdsOf (rwalkBack w)) S) q) = q := by
      apply members_tell_all
      rw [side_runs_members, side_runs_members]
      have len : (members S.length q).length = S.length := by
        have : ∀ (k : ℕ) (q : Outs (rings n k)), (members k q).length = k := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih => intro q; simp [members, ih]
        exact this _ _
      exact each_walked_back_and_done S _ len
    rw [← hW] at r
    calc doneTo (holdsOf (rwalkBack W)) q = doneTo (holdsOf (rwalkBack W)) (doneTo (holdsOf W) (doneTo (sideRuns (fun w => holdsOf (rwalkBack w)) S) q)) := by rw [r]
      _ = _ := (walk_back_undoes W _).1
  have ends2 : ∀ p : Outs n, members S.length (doneTo (holdsOf (rwalkBack W)) (many p S.length)) = endsAfter (back S) [p] := by
    intro p
    rw [bk, side_runs_members, members_many, zip]
    rw [endsAfter, back, List.flatMap_map]; exact (one_each S _).symm
  have one : ∀ p : Outs n, famNum [p] = phases p := fun p => by simp [famNum]
  refine ⟨W, fun p => ⟨ends1 p, ?_⟩, fun p => ⟨ends2 p, ?_⟩, fun x hx => a_run_walked_back_is_the_same_object m e C W x hx⟩
  · rw [ends1, endsAfter_num, one, turnOf, smul_mulVec, smul_smul, mul_inv_cancel₀ l0, one_smul]
  · rw [ends2, endsAfter_num, one, back, runNum_back, turnOf, conjTranspose_smul, star_trivial, smul_mulVec, smul_smul, mul_inv_cancel₀ l0, one_smul]

/-- There is a run that knocks ring 0 `a` times and each of the rings read `b` times. -/
theorem both_knocked (a b : ℕ) : ∃ w : List (RMove (n + 1)), ract w = diagonal fun r => Complex.I ^ (Fin.cons a (fun _ => b) : Fin (n + 1) → ℕ) r := by
  obtain ⟨w, hw⟩ := turns_after_an_exchange_are_a_run (Fin.cons a (fun _ => b) : Fin (n + 1) → ℕ) 1
  exact ⟨w, by rw [hw, P_one', Matrix.mul_one]⟩

theorem times_num (k : ℕ) (P : List (Outs n)) : famNum (times k P) = (k : ℝ) • famNum P := by
  induction k with
  | zero => simp [times, famNum]
  | succ k ih => rw [times, List.replicate_succ, List.flatten_cons, famNum_append, ← times, ih]; push_cast; module

end APFSib.K3OnTheOccupant

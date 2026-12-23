/-
name: APFSib_a_context_of_m_times_n_held_rings_read_as_two_members_each_steps_by_one_step_of_it_in_either_order_and_one_knock_of_either_is_its_one_knock
title: A context of m times n held rings read as two members: each steps by one step of it, in either order, and one knock of either is its one knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K4 on the rebuilt occupant, Closet 6467fb5fa, 22 December 2026, on the author's word to him of 12:08, "We got k3. Let's roll on k4!";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Ring (i, j) is the first member's ring i at the second member's ring j. All are read against ring 0.
 1. a_pair_reads_the_product: what the first holds, carried across the second, is one reading; its number is the two numbers multiplied ring by ring.
 2. a_step_of_either_is_one_step_of_the_pair; the_two_members_steps_go_in_either_order, on everything the context can hold.
 3. one_knock_of_either_is_one_knock_of_the_context: one knock of all of either member's rings is the one hold that knocks all the context's rings.
 4. a_members_run_in_the_context, the_members_runs_on_a_pair: a member's run, done at every ring of the other, has that member's matrix there.
note: The two members are of one occupant's context. That two occupants at one place are held so is P10, and is not said here. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoMembersOfOneContextAPairAsOneReadingAndEachMembersStepsRunsAndReadoutsDoneAtEveryRingOfTheOther
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_with_each_question_carrying_its_own_fixed_reference_so_what_is_returned_is_of_the_merged_classes
import Definitions.Def_APFSib_AQuestionsOwnReferenceWhatIsPaidAndReturnedAgainstItAndItsEffect

set_option autoImplicit false

namespace APFSib.K4OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

open scoped Kronecker

variable {m n : ℕ}

/-- **1. A pair is one reading of the context,** and its number is the two members' numbers multiplied ring by ring. -/
theorem a_pair_reads_the_product (a : Outs m) (b : Outs n) (i : Fin m) (j : Fin n) :
    phases (across a b) (ringAt (i, j)) = phases a i * phases b j := by
  simp only [phases, across, Equiv.symm_apply_apply]
  rcases h1 : a (i, false) <;> rcases h2 : a (i, true) <;> rcases h3 : b (j, false) <;> rcases h4 : b (j, true) <;>
    simp [ph, h1, h2]

theorem firsts_reads (h : Hold m) (q : Outs (m * n)) (i : Fin m) (j : Fin n) :
    phases ((firsts n h).act q) (ringAt (i, j)) = unitOf (h.b i) (h.c i) * phases q (ringAt (h.σ i, j)) := by
  rw [unit_of_a_hold]
  simp only [firsts, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]

theorem seconds_reads (h : Hold n) (q : Outs (m * n)) (i : Fin m) (j : Fin n) :
    phases ((seconds m h).act q) (ringAt (i, j)) = unitOf (h.b j) (h.c j) * phases q (ringAt (i, h.σ j)) := by
  rw [unit_of_a_hold]
  simp only [seconds, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]

theorem alike_ring_by_ring {q q' : Outs (m * n)} (h : ∀ i j, phases q (ringAt (i, j)) = phases q' (ringAt (i, j))) : q = q' :=
  phases_tell_all (funext fun r => by
    obtain ⟨⟨i, j⟩, rfl⟩ := ringAt.surjective r; exact h i j)

/-- **2. A step of either member is one step of the context,** and it does to the pair what it does to that member. -/
theorem a_step_of_either_is_one_step_of_the_pair (h : Hold m) (h' : Hold n) (a : Outs m) (b : Outs n) :
    (firsts n h).act (across a b) = across (h.act a) b ∧ (seconds m h').act (across a b) = across a (h'.act b) := by
  constructor <;> refine alike_ring_by_ring fun i j => ?_
  · rw [firsts_reads, a_pair_reads_the_product, a_pair_reads_the_product, unit_of_a_hold]; ring
  · rw [seconds_reads, a_pair_reads_the_product, a_pair_reads_the_product, unit_of_a_hold]; ring

/-- **3. The two members' steps go in either order,** on everything the context can hold, pair or not. -/
theorem the_two_members_steps_go_in_either_order (h : Hold m) (h' : Hold n) (q : Outs (m * n)) :
    (firsts n h).act ((seconds m h').act q) = (seconds m h').act ((firsts n h).act q) := by
  refine alike_ring_by_ring fun i j => ?_
  rw [firsts_reads, seconds_reads, seconds_reads, firsts_reads]; ring

/-- **4. One turn, the same way round.** Knock all of the first member's rings once, or all of the second's: either is the
one hold that knocks all the context's rings once. -/
theorem one_knock_of_either_is_one_knock_of_the_context :
    firsts n (everyRing m) = everyRing (m * n) ∧ seconds m (everyRing n) = everyRing (m * n) := by
  have e : (ringAt.symm.trans (Equiv.prodCongr (1 : Equiv.Perm (Fin m)) (Equiv.refl (Fin n)))).trans ringAt = 1 := by
    refine Equiv.ext fun r => ?_
    show ringAt ((ringAt.symm r).1, (ringAt.symm r).2) = r
    exact ringAt.apply_symm_apply r
  exact ⟨by unfold firsts everyRing; rw [e], by unfold seconds everyRing; exact congrArg (fun σ => (⟨σ, _, _⟩ : Hold _)) e⟩

theorem inFirst_apply (X : Matrix (Fin m) (Fin m) ℂ) :
    inFirst n X = (X ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)).submatrix ringAt.symm ringAt.symm := rfl

theorem inSecond_apply (X : Matrix (Fin n) (Fin n) ℂ) :
    inSecond m X = ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ X).submatrix ringAt.symm ringAt.symm := rfl

theorem both_together (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    inFirst n X * inSecond m Y = (X ⊗ₖ Y).submatrix ringAt.symm ringAt.symm := by
  rw [inFirst_apply, inSecond_apply, submatrix_mul_equiv, ← mul_kronecker_mul, one_mul, mul_one]

theorem knocks_of_many {k : ℕ} (l : List (Fin k)) (hl : l.Nodup) :
    ract (l.map RMove.knock) = diagonal (fun r => if r ∈ l then Complex.I else 1) := by
  induction l with
  | nil => simp [ract]
  | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
      rw [List.map_cons, ract, ih hl, rmat, APFOccupant.RingWords.D, diagonal_mul_diagonal]
      congr 1; funext r
      by_cases hr : r = a
      · subst hr; simp [ha]
      · simp [Function.update, hr]

theorem ract_firstMove (k : RMove m) : ract (firstMove n k) = inFirst n (rmat k) := by
  cases k with
  | knock k =>
      have e : firstMove n (RMove.knock k) = ((List.finRange n).map fun j => ringAt (k, j)).map RMove.knock := by
        simp [firstMove]
      rw [e, knocks_of_many _ ((List.nodup_finRange n).map fun j j' h => (Prod.ext_iff.1 (ringAt.injective h)).2)]
      ext r s
      obtain ⟨⟨i, j⟩, rfl⟩ := ringAt.surjective r
      obtain ⟨⟨i', j'⟩, rfl⟩ := ringAt.surjective s
      rw [inFirst_apply, submatrix_apply, kroneckerMap_apply]
      simp only [Equiv.symm_apply_apply, rmat, APFOccupant.RingWords.D, diagonal_apply, one_apply, List.mem_map,
        List.mem_finRange, true_and, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Function.update_apply, Pi.one_apply]
      by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> by_cases h3 : k = i <;> simp [h1, h2, h3, eq_comm]
  | exch σ =>
      ext r s
      obtain ⟨⟨i, j⟩, rfl⟩ := ringAt.surjective r
      obtain ⟨⟨i', j'⟩, rfl⟩ := ringAt.surjective s
      rw [inFirst_apply, submatrix_apply, kroneckerMap_apply]
      simp only [firstMove, ract, mul_one, rmat, P, of_apply, Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, one_apply]
      by_cases h1 : i' = σ i <;> by_cases h2 : j = j' <;> simp [h1, h2, eq_comm]

theorem ract_secondMove (k : RMove n) : ract (secondMove m k) = inSecond m (rmat k) := by
  cases k with
  | knock k =>
      have e : secondMove m (RMove.knock k) = ((List.finRange m).map fun i => ringAt (i, k)).map RMove.knock := by
        simp [secondMove]
      rw [e, knocks_of_many _ ((List.nodup_finRange m).map fun j j' h => (Prod.ext_iff.1 (ringAt.injective h)).1)]
      ext r s
      obtain ⟨⟨i, j⟩, rfl⟩ := ringAt.surjective r
      obtain ⟨⟨i', j'⟩, rfl⟩ := ringAt.surjective s
      rw [inSecond_apply, submatrix_apply, kroneckerMap_apply]
      simp only [Equiv.symm_apply_apply, rmat, APFOccupant.RingWords.D, diagonal_apply, one_apply, List.mem_map,
        List.mem_finRange, true_and, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Function.update_apply, Pi.one_apply]
      by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> by_cases h3 : k = j <;> simp [h1, h2, h3, eq_comm]
  | exch σ =>
      ext r s
      obtain ⟨⟨i, j⟩, rfl⟩ := ringAt.surjective r
      obtain ⟨⟨i', j'⟩, rfl⟩ := ringAt.surjective s
      rw [inSecond_apply, submatrix_apply, kroneckerMap_apply]
      simp only [secondMove, ract, mul_one, rmat, P, of_apply, Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, one_apply]
      by_cases h1 : i = i' <;> by_cases h2 : j' = σ j <;> simp [h1, h2, eq_comm]

/-- **5. A member's run, done on the context, has that member's matrix there.** -/
theorem a_members_run_in_the_context (w : List (RMove m)) (w' : List (RMove n)) :
    ract (firstRun n w) = inFirst n (ract w) ∧ ract (secondRun m w') = inSecond m (ract w') := by
  constructor
  · induction w with
    | nil => simp [firstRun, ract]
    | cons k w ih =>
        have : firstRun n (k :: w) = firstMove n k ++ firstRun n w := by simp [firstRun]
        rw [this, ract_app, ih, ract_firstMove, ← map_mul]; rfl
  · induction w' with
    | nil => simp [secondRun, ract]
    | cons k w ih =>
        have : secondRun m (k :: w) = secondMove m k ++ secondRun m w := by simp [secondRun]
        rw [this, ract_app, ih, ract_secondMove, ← map_mul]; rfl

/-- **6. A member's run, done as holds of the context's rings, takes a pair to the pair of what that member's run gives.**
The two members' runs may be done in either order, from anything the context holds. -/
theorem the_members_runs_on_a_pair (w : List (RMove m)) (w' : List (RMove n)) :
    (∀ (a : Outs m) (b : Outs n), doneTo (holdsOf (firstRun n w)) (across a b) = across (doneTo (holdsOf w) a) b ∧
      doneTo (holdsOf (secondRun m w')) (across a b) = across a (doneTo (holdsOf w') b)) ∧
    ∀ q : Outs (m * n), doneTo (holdsOf (firstRun n w)) (doneTo (holdsOf (secondRun m w')) q) =
      doneTo (holdsOf (secondRun m w')) (doneTo (holdsOf (firstRun n w)) q) := by
  have kr : ∀ (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) (a : Outs m) (b : Outs n) (i : Fin m) (j : Fin n),
      ((X ⊗ₖ Y).submatrix ringAt.symm ringAt.symm *ᵥ phases (across a b)) (ringAt (i, j)) =
        (X *ᵥ phases a) i * (Y *ᵥ phases b) j := by
    intro X Y a b i j
    simp only [mulVec, dotProduct, submatrix_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp (ringAt (m := m) (n := n)), Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [a_pair_reads_the_product, Equiv.symm_apply_apply, kroneckerMap_apply]; ring
  refine ⟨fun a b => ⟨alike_ring_by_ring fun i j => ?_, alike_ring_by_ring fun i j => ?_⟩, fun q => phases_tell_all ?_⟩
  · rw [a_run_does_what_its_matrix_does, (a_members_run_in_the_context w w').1, inFirst_apply, kr, a_pair_reads_the_product,
      a_run_does_what_its_matrix_does, one_mulVec]
  · rw [a_run_does_what_its_matrix_does, (a_members_run_in_the_context w w').2, inSecond_apply, kr, a_pair_reads_the_product,
      a_run_does_what_its_matrix_does, one_mulVec]
  · simp only [a_run_does_what_its_matrix_does, mulVec_mulVec, (a_members_run_in_the_context w w').1,
      (a_members_run_in_the_context w w').2]
    congr 1
    rw [both_together, inFirst_apply, inSecond_apply, submatrix_mul_equiv, ← mul_kronecker_mul, one_mul, mul_one]

end APFSib.K4OnTheOccupant

/-
name: APFAuditor_the_signed_count_of_a_ring_is_a_difference_of_two_full_bills_and_its_rate_along_loops_of_that_ring_alone_is_the_count_after_a_knock
title: The signed count of a ring is a difference of two full bills, and its rate along loops of that ring alone is the count after a knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 287, Closet 3b77de3c4, 22 December 2026; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. pairOfBills, actual, readTurn: the difference of the bills of two full tests that differ in one bit of ring r is e where that bit ends unmarked and minus e
    where it ends marked; summed over a family it is e times the signed count, and over e and the reference it is the signed part of the turn.
 2. rateByBills, oneRingRate: along finer loops, for the second of loops that turn ring r and leave the others, the scaled change of that difference
    comes to the signed count after one knock, for every family of preparations.
 3. fixedWidth: every word of the context ends at the width it began at.
 4. besideLink: in a context that holds two resolutions side by side, one allowed word undoes the first's run and does the second's, keeps no record
    and pays nothing.
note: The Auditor: the rate is in the chosen angle, and is no law of elapsed time. The width stays the same throughout besideLink, and no record is carried across widths. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TwoFullTestsThatDifferInOneBitAndTheDifferenceOfTheirBillsOverAFamily
import Theorems.Thm_APFBuilder_K3s_loops_are_made_of_full_runs_from_the_seat_on_the_same_rings_each_at_no_more_than_the_whole_bill_and_so_is_the_later_test_that_sees_a_turn
import Definitions.Def_APFAuditor_TheFullWordOfOneEntryFromTheSeatWhatItDrawsWhatItPaysAndTheTableOfAFamily
import Theorems.Thm_APFAuditor_each_entry_of_K2s_comparison_is_one_full_run_from_the_seat_on_the_same_rings_and_the_ratio_of_the_two_sums_is_the_states_reading
import Definitions.Def_APFSib_TheEffectiveGroupOfOneRingAndOfOneRingTurnedAloneAsTheRotationsOfARealPair
import Definitions.Def_APFSib_TheTurnASettledFamilyGivesOneRingAndTheSettledFamiliesAsTheUnitaryGroupOfTheRings
import Definitions.Def_APFSib_TheSettledFamiliesWhoseLoopsTurnOneRingAndLeaveTheOthers
import Definitions.Def_APFSib_TheGroupOfSettledFamiliesWhereTheySettleThoseThatKeepOneRingThoseThatTurnOneRingAloneAndRingZeroTurnedWithTheRest
import Definitions.Def_APFSib_TheTableOfATurnsCompletedScoresAFamilyOfLoopsThatSettlesAndReadingsHeldSideBySide
import Definitions.Def_APFSib_TheTurnWhoseHalfHasAGivenSlopeAndTheMovesOfAContextCanBeListed
import Theorems.Thm_APFSib_K3_with_the_circle_exact_on_the_rebuilt_occupant_the_settled_families_of_loops_of_one_ring_are_SO2_and_the_other_clauses_together
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers
import Definitions.Def_APFSib_CayleysTurnOfAMatrixAndTheSetOfTurnsThatLoopsMake
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes

set_option autoImplicit false

namespace APFAuditor.Read287

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant APFAuditor.Fixed284

variable {n : ℕ} (e : NNReal) (T : Outs n → List (Hold n)) (hT : ∀ q, Tests (T q) q)

theorem bipolar (r : Fin n) (x : Outs n) :
    (alike (plusQ r) x : ℝ) - (alike (minusQ r) x : ℝ) = signOf x r := by
  rw [alike_eq_sum, alike_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single r]
  · cases ha : x (r,false) <;> simp [plusQ, minusQ, signOf, ha]
  · intro b _ hb
    simp [plusQ, minusQ, hb]
  · simp

include hT in
theorem pairOfBills (r : Fin n) (w : List (RMove n)) (p : Outs n) :
    entry e T (plusQ r) w p - entry e T (minusQ r) w p =
      (e : ℝ) * signOf (doneTo (holdsOf w) p) r := by
  have one : ∀ q, entry e T q w p = (e : ℝ) * (alike q (doneTo (holdsOf w) p) : ℝ) - (e : ℝ) * (2*n) / 2 := by
    intro q
    rw [entry_eq, runScore, show endsOf T [q] [w] [p] = [doneTo (holdsOf w ++ T q) p] by simp [endsOf],
      of_one_it_is_the_bill_less_half_the_whole, doneTo_append, what_reads_marked_at_the_end _ _ _ (hT q)]
  rw [one, one, ← bipolar r]
  ring

include hT in
theorem actual (r : Fin n) (S : List (List (RMove n))) (P : List (Outs n)) :
    contrast e T r S P = (e : ℝ) * signedCount r (endsAfter S P) := by
  have a : ∀ w : List (RMove n),
      (P.map fun p => entry e T (plusQ r) w p - entry e T (minusQ r) w p).sum =
      (e : ℝ) * signedCount r (P.map (doneTo (holdsOf w))) := by
    intro w
    induction P with
    | nil => simp [signedCount]
    | cons p P ih =>
      simp only [signedCount, List.map_cons, List.sum_cons, mul_add] at ih ⊢
      rw [pairOfBills e T hT, ih]
  induction S with
  | nil => simp [contrast, signedCount, endsAfter]
  | cons w S ih =>
    change _ + contrast e T r S P = (e : ℝ) * signedCount r (P.map (doneTo (holdsOf w)) ++ endsAfter S P)
    dsimp only
    rw [a w, ih]
    simp [signedCount, mul_add]

include hT in
theorem readTurn (he : 0 < e) (r : Fin n) (S : List (List (RMove n))) (P : List (Outs n)) (L : ℕ) :
    contrast e T r S P / ((e : ℝ) * L) = shown ((turnOf L S *ᵥ famNum P) r) := by
  have en : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  rw [actual e T hT, signed_count_is_shown, endsAfter_num, turnOf, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, shown, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  rw [mul_div_mul_left _ _ en]
  ring

include hT in
theorem rateByBills (he : 0 < e) (r : Fin n) :
    ∃ (L : ℕ → ℕ) (S : ℕ → List (List (RMove n))),
      (∀ k, IsLoop (e : ℝ) T (L k) (S k)) ∧
      ∀ P : List (Outs n), Filter.Tendsto (fun k : ℕ => (k / 2 : ℝ) *
        (contrast e T r (S k) P / ((e : ℝ) * L k) - signedCount r P)) Filter.atTop
          (nhds (signedCount r (P.map cknock))) := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  obtain ⟨a, b, _⟩ := the_rate_along_the_loops r
  unfold CommonTurn at a
  choose L S h using a
  refine ⟨L, S, fun k => (loop_iff _ en T hT _ _).mpr (h k).1, fun P => ?_⟩
  apply (b P).congr'
  apply Filter.Eventually.of_forall
  intro k
  dsimp only
  rw [readTurn e T hT he, (h k).2, Matrix.smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]

include hT in
theorem oneRingRate (he : 0 < e) (r : Fin n) :
    ∃ (L : ℕ → ℕ) (S : ℕ → List (List (RMove n))),
      (∀ k, IsLoop (e : ℝ) T (L k) (S k) ∧
        turnOf (L k) (S k) = turnOne r (((k : ℂ) + Complex.I) ^ 2 / ((k : ℂ) ^ 2 + 1))) ∧
      ∀ P : List (Outs n), Filter.Tendsto (fun k : ℕ => (k / 2 : ℝ) *
        (contrast e T r (S k) P / ((e : ℝ) * L k) - signedCount r P)) Filter.atTop
          (nhds (signedCount r (P.map cknock))) := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have a : ∀ k : ℕ, turnOne r (((k : ℂ) + Complex.I) ^ 2 / ((k : ℂ) ^ 2 + 1)) ∈ LoopTurns n := by
    intro k
    have w0 : (⟨k, 1⟩ : GaussianInt) ≠ 0 := by intro h; have := congrArg Zsqrtd.im h; simp at this
    have eq : GaussianInt.toComplex (⟨k,1⟩ : GaussianInt) ^ 2 / ((⟨k,1⟩ : GaussianInt).norm : ℂ) =
        ((k : ℂ) + Complex.I) ^ 2 / ((k : ℂ) ^ 2 + 1) := by
      congr 1
      · simp [GaussianInt.toComplex_def']
      · simp [Zsqrtd.norm]; ring
    rw [← eq]
    exact (one_ring_turned_against_the_others r).1 ⟨k,1⟩ w0
  change ∀ k : ℕ, ∃ L S, LoopNum L S ∧ turnOf L S =
    turnOne r (((k : ℂ) + Complex.I) ^ 2 / ((k : ℂ) ^ 2 + 1)) at a
  choose L S h using a
  refine ⟨L, S, fun k => ⟨(loop_iff _ en T hT _ _).mpr (h k).1, (h k).2⟩, fun P => ?_⟩
  apply ((the_rate_along_the_loops r).2.1 P).congr'
  apply Filter.Eventually.of_forall
  intro k
  dsimp only
  rw [readTurn e T hT he, (h k).2]
  simp [turnOne, mulVec_diagonal]

theorem fixedWidth {g h : ℕ} (w : Word Fr g h) : g = h := by
  induction w with
  | nil => rfl
  | cons f _ ih => cases f <;> exact ih

theorem besideLink (m : Made) (C : ℕ → NNReal) {a b : ℕ}
    (A : List (RMove a)) (B : List (RMove b)) :
    ∃ l : List (Hold (a+b)), ∀ (p : Outs a) (q : Outs b) (x : StM m (a+b)), x.2 = ∅ →
      readAgainst (m.outs _ x.1) = beside (doneTo (holdsOf A) p) q →
      ∃ y : StM m (a+b), y.2 = ∅ ∧
        readAgainst (m.outs _ y.1) = beside p (doneTo (holdsOf B) q) ∧
        Executes (stepM m) (after l (Word.nil _)) x y ∧
        CtM m e C _ x ⟨_, after l (Word.nil _)⟩ ∧
        calibration e (a+b) (resource (a+b) ⟨_, after l (Word.nil _)⟩) = 0 := by
  let l := (holdsOf (rwalkBack A)).map (left b) ++ (holdsOf B).map (right a)
  refine ⟨l, ?_⟩
  intro p q x hx h
  obtain ⟨y, hy, ht, ex⟩ := holds_run m l x hx
  have pay : calibration e (a+b) (resource (a+b) ⟨_, after l (Word.nil _)⟩) = 0 := by
    rw [bill, after_draws]
    simp [drawn]
  refine ⟨y, hy, ?_, ex _ y rfl, ⟨⟨y, ex _ y rfl⟩, by rw [pay]; exact bot_le⟩, pay⟩
  rw [ht, h]
  unfold l
  rw [doneTo_append, left_run, (walk_back_undoes A p).1, right_run]

end APFAuditor.Read287

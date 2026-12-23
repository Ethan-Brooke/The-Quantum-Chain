/-
name: APFSib_K3_with_the_circle_exact_on_the_rebuilt_occupant_the_settled_families_of_loops_of_one_ring_are_SO2_and_the_other_clauses_together
title: K3 with the circle exact on the rebuilt occupant: the settled families of loops of one ring are SO(2), and the other clauses together
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 with the circle exact, Closet 9f074a614, 22 December 2026, on the author's word to him of 11:17, "Let's strengthen the weak spots, esp circle";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 K3_with_the_circle_exact says all that K3_on_the_rebuilt_occupant (row 4186) says, and besides:
 16 to 18. The settled families of the loops that keep a ring, and of those that turn it alone, are SO(2) exactly, told apart by completed scores; for
    the second the action on the ring is faithful. All the settled families are the unitary group.
 How fine: at most 2 N^2 runs for 2/N, and never less than the root of two over the number of runs.
 14. A loop is one closed run of a context with rings for each member, and there and back is the same object, for nothing.
 13. The rate along the loops themselves is the signed count after a knock, and two families stand at nought with opposite rates.
 24. With ring 0 turned too, no completed score sees it exactly when the two turns are one.
note: Offered to the Auditor in place of row 4186. The Auditor (287) passes the settled circle and the finite tests, and keeps K3 open on one identification: that a settled family is the family of finer contexts. A settled family is not one loop. The rebuilt occupant only. The bound name of a matrix is written Un, as the gate asks. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheEffectiveGroupOfOneRingAndOfOneRingTurnedAloneAsTheRotationsOfARealPair
import Theorems.Thm_APFSib_every_turn_of_one_ring_is_where_some_family_settles_and_for_one_ring_turned_alone_what_counts_as_nothing_is_what_no_completed_score_sees
import Theorems.Thm_APFSib_with_ring_0_turned_by_one_turn_and_the_rings_read_by_another_no_completed_score_sees_it_exactly_when_the_two_turns_are_one
import Theorems.Thm_APFSib_a_loop_is_one_closed_run_of_a_context_with_rings_for_each_member_and_that_run_walked_back_is_the_loop_walked_back
import Theorems.Thm_APFSib_a_family_of_loops_settles_in_every_completed_score_exactly_when_what_it_does_settles_and_then_at_a_unitary_turn
import Theorems.Thm_APFSib_a_family_of_at_most_two_N_squared_runs_comes_as_near_as_two_over_N_to_every_turn_and_no_family_of_M_runs_turns_a_ring_by_less_than_the_root_of_two_over_M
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

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun Filter

variable {n : ℕ} (m : Made) (e : NNReal) (C : ℕ → NNReal) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include hT in
/-- **K3 on the rebuilt occupant, with the circle exact.** All that `K3_on_the_rebuilt_occupant` says, and these besides. -/
theorem K3_with_the_circle_exact (he : 0 < e) (hn : 2 ≤ n) :
    type_of% (K3_on_the_rebuilt_occupant m e C T hT he hn) ∧
    -- 16 to 18, exactly. A turn's table is read off completed scores. A family of loops settles when its table does. The settled
    -- families that keep a ring to itself, those being nothing that leave every signed count of the ring where it began, are `SO(2)`;
    -- and all the settled families, told apart by where their completed scores settle, are the unitary group
    ((∀ (L : ℕ) (S : List (List (RMove n))) (o p : Outs n), table n (turnOf L S) o p = runScore (e : ℝ) T [o] S [p] / (e * L)) ∧
      (∀ r : Fin n, Nonempty ((SettledAlone r ⧸ (ringSettledAt r).ker) ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
        ∀ s : SettledAlone r, s ∈ (ringSettledAt r).ker ↔
          ∀ P : List (Outs n), Tendsto (fun k => shown ((doing s.1.1 k *ᵥ famNum P) r)) atTop (nhds (signedCount r P))) ∧
      Nonempty ((Settled n ⧸ (settledAt n).ker) ≃* Matrix.unitaryGroup (Fin n) ℂ) ∧
      ∀ s t : Settled n, settledAt n s = settledAt n t ↔
        ∀ o p : Outs n, Tendsto (fun k => table n (doing s.1 k) o p - table n (doing t.1 k) o p) atTop (nhds 0)) ∧
    -- 16 to 18 again, for the loops that turn one ring and leave the others. Their settled families are `SO(2)` too, and what is
    -- counted as nothing is just what no completed score of the whole context sees, so the action on the one ring is faithful
    (∀ r : Fin n, Nonempty ((SettledOne r ⧸ (oneSettledAt r).ker) ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
      (∀ s : SettledOne r, ((settledAt n s.1 : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) = turnOne r (oneSettledAt r s : ℂ)) ∧
      ∀ s : SettledOne r, s ∈ (oneSettledAt r).ker ↔
        ∀ o p : Outs n, Tendsto (fun k => table n (doing s.1.1 k) o p - table n 1 o p) atTop (nhds 0)) ∧
    -- how fine, and what it takes: at most `2 N²` runs for `2 / N`; and never less than the root of two over the number of runs
    ((∀ u : ℂ, ‖u‖ = 1 → ∀ N : ℕ, 1 ≤ N → ∃ (L : ℕ) (S : List (List (RMove n))) (z : ℂ), LoopNum L S ∧ turnOf L S = z • 1 ∧
        ‖z - u‖ ≤ 2 / N ∧ S.length ≤ 2 * N ^ 2 ∧ L ≤ 2 * N ^ 2 ∧ ∀ w ∈ S, ∃ k : ℕ, ract w = Complex.I ^ k • 1) ∧
      ∀ (r : Fin n) (L : ℕ) (S : List (List (RMove n))), LoopNum L S → ∀ z : ℂ, turnOf L S *ᵥ Pi.single r 1 = z • Pi.single r 1 →
        L ≤ S.length ∧ (z ≠ 1 → 2 / (L : ℝ) ≤ ‖z - 1‖ ^ 2 ∧ 2 / (S.length : ℝ) ≤ ‖z - 1‖ ^ 2)) ∧
    -- 14: a loop is one closed run of a context with rings for each member, and there and back is the same object, for nothing
    (∀ (L : ℕ) (S : List (List (RMove n))), LoopNum L S → ∃ W : List (RMove (rings n S.length)),
      (∀ p : Outs n, members S.length (doneTo (holdsOf W) (many p S.length)) = endsAfter S [p] ∧
        famNum (members S.length (doneTo (holdsOf W) (many p S.length))) = (L : ℝ) • (turnOf L S *ᵥ phases p)) ∧
      (∀ p : Outs n, members S.length (doneTo (holdsOf (rwalkBack W)) (many p S.length)) = endsAfter (back S) [p] ∧
        famNum (members S.length (doneTo (holdsOf (rwalkBack W)) (many p S.length))) = (L : ℝ) • ((turnOf L S)ᴴ *ᵥ phases p)) ∧
      ∀ x : StM m (rings n S.length), x.2 = ∅ → ∀ l ∈ [W ++ rwalkBack W, rwalkBack W ++ W], ∃ y : StM m (rings n S.length),
        Executes (stepM m) (after (holdsOf l) (Word.nil _)) x y ∧ y.2 = ∅ ∧ drawn (after (holdsOf l) (Word.nil (rings n S.length))) = ∅ ∧
          APFB01.physicalClass (CtM m e C _) y = APFB01.physicalClass (CtM m e C _) x) ∧
    -- 13: the rate of change along the loops themselves is the count after a knock, and two families stand at nought with opposite rates
    (∀ r : Fin n, (∀ k : ℕ, CommonTurn n (((k : ℂ) + Complex.I) ^ 2 / ((k : ℂ) ^ 2 + 1))) ∧
      (∀ P : List (Outs n), Tendsto (fun k : ℕ => (k / 2 : ℝ) *
        (shown (((k : ℂ) + Complex.I) ^ 2 / ((k : ℂ) ^ 2 + 1) * famNum P r) - signedCount r P)) atTop (nhds (signedCount r (P.map cknock)))) ∧
      ∃ P Q : List (Outs n), signedCount r P = 0 ∧ signedCount r Q = 0 ∧ signedCount r (P.map cknock) = -2 ∧ signedCount r (Q.map cknock) = 2) ∧
    -- 24: with ring 0 turned by `z₀` and the rings read by `z`, no completed score of any kind sees it exactly when they are one turn
    ∀ (L₀ L : ℕ), 1 ≤ L₀ → 1 ≤ L → ∀ z₀ z : ℂ, ‖z₀‖ = 1 → ‖z‖ = 1 → ∀ A B : List ℕ, knockNum A = L₀ * z₀ → knockNum B = L * z →
      ((∀ (P : List (Outs (n + 1))) (E : List (Outs n)) (S : List (List (RMove n))),
        runScore (e : ℝ) T E S ((bothTurned A B P).map readAgainst) = runScore (e : ℝ) T E S (times (L₀ * L) (P.map readAgainst))) ↔ z = z₀) := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : 1 ≤ n := le_trans one_le_two hn
  exact ⟨K3_on_the_rebuilt_occupant m e C T hT he hn,
    ⟨the_table_is_read_off_completed_scores _ en T hT,
      fun r => ⟨⟨the_effective_group_of_a_ring_is_SO2 r⟩, no_turn_exactly_when_every_signed_count_settles_where_it_began r⟩,
      ⟨the_effective_group_is_the_unitary_group h1⟩, settled_alike_exactly_when_scored_alike⟩,
    fun r => ⟨⟨the_effective_group_of_a_ring_turned_alone_is_SO2 r⟩, settled_one r, the_action_on_the_one_ring_is_faithful r⟩,
    ⟨every_turn_is_had_as_near_as_two_over_N, no_family_turns_a_ring_by_less⟩, a_loop_is_one_closed_run m e C, the_rate_along_the_loops,
    fun L₀ L a b z₀ z c d A B f g => what_no_completed_score_sees_is_the_common_turn h1 _ en T hT L₀ L a b z₀ z c d A B f g⟩

end APFSib.K3OnTheOccupant

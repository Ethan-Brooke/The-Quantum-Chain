/-
name: APFSib_the_settled_families_are_told_apart_by_where_their_completed_scores_settle_and_every_unitary_turn_is_one
title: The settled families are told apart by where their completed scores settle, and every unitary turn is one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 with the circle exact, Closet 9f074a614, 22 December 2026, on the author's word to him of 11:17, "Let's strengthen the weak spots, esp circle";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. it_settles_there, settled_at_unique: a settled family settles at one unitary turn.
 2. settled_alike_exactly_when_scored_alike: two settle at one turn exactly when every completed score settles alike.
 3. every_unitary_turn_is_settled_at.
 4. settled_alone: a family that keeps a ring to itself settles keeping it, at a number of size one. one_is_alone.
note: A settled family is a family of loops, and not one loop. The bound name of a matrix is written Un, as the gate asks. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheGroupOfSettledFamiliesWhereTheySettleThoseThatKeepOneRingThoseThatTurnOneRingAloneAndRingZeroTurnedWithTheRest
import Definitions.Def_APFSib_TheSettledFamiliesWhoseLoopsTurnOneRingAndLeaveTheOthers
import Theorems.Thm_APFSib_a_family_of_loops_settles_in_every_completed_score_exactly_when_what_it_does_settles_and_then_at_a_unitary_turn
import Theorems.Thm_APFSib_a_family_of_at_most_two_N_squared_runs_comes_as_near_as_two_over_N_to_every_turn_and_no_family_of_M_runs_turns_a_ring_by_less_than_the_root_of_two_over_M
import Theorems.Thm_APFSib_K3_on_the_rebuilt_occupant_its_clauses_together_on_the_fragment_of_K1_and_K2_with_the_circle_read_to_any_fineness_as_a_closure
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers
import Definitions.Def_APFSib_CayleysTurnOfAMatrixAndTheSetOfTurnsThatLoopsMake
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

section

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun Filter

variable {n : ℕ}

theorem it_settles_there (s : Settled n) : Tendsto (doing s.1) atTop (nhds ((settledAt n s : Matrix.unitaryGroup (Fin n) ℂ) : Mt n)) :=
  ((settles_exactly_when_what_it_does_settles s.1).1 s.2).choose_spec

theorem settled_at_unique (s : Settled n) (Un : Matrix.unitaryGroup (Fin n) ℂ) (h : Tendsto (doing s.1) atTop (nhds (Un : Mt n))) :
    settledAt n s = Un := Subtype.ext (tendsto_nhds_unique (it_settles_there s) h)

/-- **4. Two settled families settle at one turn exactly when every completed score settles alike.** -/
theorem settled_alike_exactly_when_scored_alike (s t : Settled n) : settledAt n s = settledAt n t ↔
    ∀ o p : Outs n, Tendsto (fun k => table n (doing s.1 k) o p - table n (doing t.1 k) o p) atTop (nhds 0) := by
  have ct : Continuous (table n) := LinearMap.continuous_of_finiteDimensional _
  have lim : ∀ (s : Settled n) (o p : Outs n), Tendsto (fun k => table n (doing s.1 k) o p) atTop (nhds (table n (settledAt n s) o p)) :=
    fun s o p => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((ct.tendsto _).comp (it_settles_there s)) o) p
  constructor
  · intro h o p
    have := (lim s o p).sub (lim t o p)
    rwa [h, sub_self] at this
  · intro h
    apply Subtype.ext
    apply the_table_tells_turns_apart
    funext o p
    exact sub_eq_zero.1 (tendsto_nhds_unique ((lim s o p).sub (lim t o p)) (h o p))

/-- Every unitary turn is where some family of loops settles. -/
theorem every_unitary_turn_is_settled_at (hn : 1 ≤ n) : Function.Surjective (settledAt n) := by
  intro Un
  have u : (Un : Mt n) ∈ closure (LoopTurns n) := by
    rw [the_loops_close_to_all_unitary_turns hn]; exact mem_unitaryGroup_iff'.1 Un.2
  obtain ⟨x, hx, lim⟩ := mem_closure_iff_seq_limit.1 u
  have h : ∀ k, ∃ V : loopGroup n, ((V : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) = x k := by
    intro k
    obtain ⟨L, S, a, b⟩ := hx k
    exact ⟨⟨⟨turnOf L S, mem_unitaryGroup_iff'.2 (turnOf_unitary L S a)⟩, L, S, a, rfl⟩, b⟩
  choose s hs using h
  have e : doing s = x := funext hs
  have t : Tendsto (doing s) atTop (nhds (Un : Mt n)) := by rw [e]; exact lim
  exact ⟨⟨s, (settles_exactly_when_what_it_does_settles s).2 ⟨Un, t⟩⟩, settled_at_unique _ Un t⟩

/-- It settles keeping the ring to itself, at a number of size one. -/
theorem settled_alone (r : Fin n) (s : SettledAlone r) :
    (((settledAt n s.1 : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) *ᵥ Pi.single r 1 =
      ((settledAt n s.1 : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) r r • Pi.single r 1) ∧
      ‖((settledAt n s.1 : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) r r‖ = 1 := by
  set Un := ((settledAt n s.1 : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) with hU
  have col : ∀ i, i ≠ r → Un i r = 0 := by
    intro i hi
    have l : Tendsto (fun k => doing s.1.1 k i r) atTop (nhds (Un i r)) :=
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (it_settles_there s.1) i) r
    have z : (fun k => doing s.1.1 k i r) = fun _ => 0 := by
      funext k
      obtain ⟨z, hz⟩ := s.2 k
      have := congrFun hz i
      simpa [mulVec_single_one, hi] using this
    rw [z] at l
    exact (tendsto_nhds_unique l tendsto_const_nhds)
  have k : Un *ᵥ Pi.single r 1 = Un r r • Pi.single r 1 := by
    funext i
    rw [mulVec_single_one]
    by_cases hi : i = r
    · subst hi; simp
    · simp [col i hi, hi]
  refine ⟨k, ?_⟩
  have u : Unᴴ * Un = 1 := mem_unitaryGroup_iff'.1 (settledAt n s.1).2
  have b := congrFun (congrFun u r) r
  rw [Matrix.mul_apply, Finset.sum_eq_single r (fun i _ hi => by rw [col i hi, mul_zero]) (by simp)] at b
  rw [conjTranspose_apply, one_apply_eq, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at b
  have : ‖Un r r‖ ^ 2 = 1 := by exact_mod_cast b
  nlinarith [norm_nonneg (Un r r), sq_nonneg (‖Un r r‖ - 1)]

end

section

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun Filter

variable {n : ℕ}

theorem one_is_alone (r : Fin n) : SettledOne r ≤ SettledAlone r := fun s hs k => by
  obtain ⟨z, hz⟩ := hs k
  exact ⟨z, by rw [hz, turnOne_keeps]⟩

end

end APFSib.K3OnTheOccupant

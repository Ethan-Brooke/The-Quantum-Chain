/-
name: APFSib_a_family_of_loops_settles_in_every_completed_score_exactly_when_what_it_does_settles_and_then_at_a_unitary_turn
title: A family of loops settles in every completed score exactly when what it does settles, and then at a unitary turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 with the circle exact, Closet 9f074a614, 22 December 2026, on the author's word to him of 11:17, "Let's strengthen the weak spots, esp circle";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. the_table_is_read_off_completed_scores: the table is each completed score, over e times the loop's reference.
 2. the_table_tells_turns_apart.
 3. settles_exactly_when_what_it_does_settles.
note: Two or more rings are not needed here. The bound name of a matrix is written Un, as the gate asks. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTableOfATurnsCompletedScoresAFamilyOfLoopsThatSettlesAndReadingsHeldSideBySide
import Theorems.Thm_APFSib_a_family_of_at_most_two_N_squared_runs_comes_as_near_as_two_over_N_to_every_turn_and_no_family_of_M_runs_turns_a_ring_by_less_than_the_root_of_two_over_M
import Theorems.Thm_APFSib_K3_on_the_rebuilt_occupant_its_clauses_together_on_the_fragment_of_K1_and_K2_with_the_circle_read_to_any_fineness_as_a_closure
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers
import Definitions.Def_APFSib_CayleysTurnOfAMatrixAndTheSetOfTurnsThatLoopsMake
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Sequences
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Analysis.Complex.Circle

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun Filter

variable {n : ℕ}

/-- **1. The table is read off completed scores,** `eps` at a time and over the loop's reference. -/
theorem the_table_is_read_off_completed_scores (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)
    (L : ℕ) (S : List (List (RMove n))) (o p : Outs n) : table n (turnOf L S) o p = runScore eps T [o] S [p] / (eps * L) := by
  have one : ∀ o : Outs n, famNum [o] = phases o := fun o => by simp [famNum]
  rw [runScore_eq eps T hT, one, one, mul_div_mul_left _ _ heps.ne', turnOf, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul, table, LinearMap.coe_mk, AddHom.coe_mk]
  rw [inv_mul_eq_div]

theorem the_table_tells_turns_apart : Function.Injective (table n) := fun Un V h =>
  the_scores_tell_maps_apart Un V fun o p => congrFun (congrFun h o) p

/-- **2. Its scores settle exactly when what it does settles,** and then it settles to a unitary turn. -/
theorem settles_exactly_when_what_it_does_settles (s : ℕ → loopGroup n) :
    Settles s ↔ ∃ Un : Matrix.unitaryGroup (Fin n) ℂ, Tendsto (doing s) atTop (nhds (Un : Mt n)) := by
  have ct : Continuous (table n) := LinearMap.continuous_of_finiteDimensional _
  constructor
  · intro h
    choose c hc using h
    have t : Tendsto (fun k => table n (doing s k)) atTop (nhds c) := tendsto_pi_nhds.2 fun o => tendsto_pi_nhds.2 fun p => hc o p
    obtain ⟨g, hg⟩ := (table n).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 the_table_tells_turns_apart)
    have cg : Continuous g := LinearMap.continuous_of_finiteDimensional _
    have t2 := (cg.tendsto c).comp t
    have e : (g ∘ fun k => table n (doing s k)) = doing s := by
      funext k; exact LinearMap.congr_fun hg (doing s k)
    rw [e] at t2
    have cl : IsClosed {Un : Mt n | Unᴴ * Un = 1} := isClosed_eq (by fun_prop) continuous_const
    have u : g c ∈ {Un : Mt n | Unᴴ * Un = 1} := cl.mem_of_tendsto t2 (Eventually.of_forall fun k => mem_unitaryGroup_iff'.1 (s k : Matrix.unitaryGroup (Fin n) ℂ).2)
    exact ⟨⟨g c, mem_unitaryGroup_iff'.2 u⟩, t2⟩
  · rintro ⟨Un, h⟩ o p
    have := (ct.tendsto _).comp h
    exact ⟨_, tendsto_pi_nhds.1 (tendsto_pi_nhds.1 this o) p⟩

end APFSib.K3OnTheOccupant

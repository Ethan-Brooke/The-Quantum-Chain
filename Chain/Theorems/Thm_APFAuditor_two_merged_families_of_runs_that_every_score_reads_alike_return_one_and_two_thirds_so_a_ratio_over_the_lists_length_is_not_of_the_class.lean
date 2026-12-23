/-
name: APFAuditor_two_merged_families_of_runs_that_every_score_reads_alike_return_one_and_two_thirds_so_a_ratio_over_the_lists_length_is_not_of_the_class
title: Two merged families of runs that every score reads alike return one and two thirds, so a ratio over the list's length is not of the class
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 281, Closet branch commit 64bb1c77e, 22 December 2026, in answer to Sib 660 and MSG builder 617; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. clash: nothing done, and the list of nothing done twice with a run turned right round, are strongly equivalent. On every family of
    preparations the first returns one and the second two thirds, and their effects differ so.
 2. noFactor: so no function of a merged family's map gives the number returned, on any preparation, over lists that are not empty.
 3. sameReference: with equal lengths as well, strongly equivalent families have one effect and return the same.
 4. fixedLinear: a reading that turns over with its state cannot be one on a state and on its reverse.
note: The Auditor, on row 4141: the statements there hold; what fails is reading that ratio as a scalar of the merged family. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_AFamilyOfRunsAsAList
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_its_clauses_together_in_one_statement_and_all_that_it_takes_is_met_together

set_option autoImplicit false

namespace APFAuditor.Return281

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open scoped ComplexOrder

open APFSib.K2OnTheOccupant

variable {n : ℕ} (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

include heps hT in
theorem clash :
    ∃ w : List (RMove n), ract w = -1 ∧
      StrongEq eps T [[]] [[],[],w] ∧
      StrongEq eps T [] [[],w] ∧
      effectOf [([] : List (RMove n))] = 1 ∧
      effectOf [[],[],w] = (2 / 3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
      ∀ P : Prep n, returned eps T P.1 [[]] = 1 ∧ returned eps T P.1 [[],[],w] = 2 / 3 := by
  obtain ⟨w, hw⟩ := the_turn_right_round_is_a_run (n := n)
  have hw0 : ract ([] : List (RMove n)) = 1 := rfl
  have v : runNum [[],[],w] = 1 := by simp [runNum,hw,hw0]
  have eff : effectOf [[],[],w] = (2 / 3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [effectOf,v,conjTranspose_one]
    rw [show [([] : List (RMove n)),[],w].length = 3 from rfl]
    push_cast
    module
  obtain ⟨one,yes,_⟩ := the_certain_effect eps heps T hT
  refine ⟨w,hw,?_,?_,one,eff,fun P => ⟨yes P,?_⟩⟩
  · apply (strongly_equivalent_exactly_when_scored_alike eps heps T hT _ _).2.mpr
    rw [v]; simp [runNum,hw0]
  · apply (strongly_equivalent_exactly_when_scored_alike eps heps T hT _ _).2.mpr
    simp [runNum,hw0,hw]
  · have u : stateOf P 1 = 1 := by
      simp only [stateOf, LinearMap.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ (size_pos P).ne'
    rw [(what_is_returned_is_the_states_reading eps heps T hT P _ (by simp)).1, eff, map_smul, u, smul_eq_mul, mul_one]

include heps hT in
theorem noFactor (P : Prep n) :
    ¬ ∃ f : Matrix (Fin n) (Fin n) ℂ → ℝ,
      ∀ S : Family n, S ≠ [] → returned eps T P.1 S = f (runNum S) := by
  obtain ⟨w,_,h,_,_,_,ans⟩ := clash eps heps T hT
  rintro ⟨f,hf⟩
  have eq := (strongly_equivalent_exactly_when_scored_alike eps heps T hT _ _).2.mp h
  have k := (ans P).1.symm.trans ((hf [[]] (by simp)).trans
    ((congrArg f eq).trans ((hf [[],[],w] (by simp)).symm.trans (ans P).2)))
  norm_num at k

include heps hT in
theorem sameReference {S S' : Family n} (eq : StrongEq eps T S S') (size : S.length = S'.length) :
    effectOf S = effectOf S' ∧ ∀ P, returned eps T P S = returned eps T P S' := by
  have h := (strongly_equivalent_exactly_when_scored_alike eps heps T hT _ _).2.mp eq
  constructor
  · rw [effectOf,effectOf,size,h]
  · intro P
    rw [returned,returned,size,runScore_eq eps T hT P S P,runScore_eq eps T hT P S' P,h]

theorem fixedLinear {V : Type*} [AddCommGroup V] (r : V → ℝ) (neg : ∀ v, r (-v) = -r v)
    (v : V) : ¬ (r v = 1 ∧ r (-v) = 1) := by
  rintro ⟨h,k⟩
  rw [neg,h] at k
  norm_num at k

end APFAuditor.Return281

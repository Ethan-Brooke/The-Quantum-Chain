/-
name: APFSib_TheFragmentInTheTargetsWordsItsSoundRepresentationByMatricesAndItsChangesAsProcesses
title: The fragment in the target's words, its sound representation by matrices, and its changes as processes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem on the rebuilt occupant, Closet d8a13b846, 22 December 2026, on the author's word to him of 15:37, "It's discharged what's next";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 1. fragment: the states, the questions, the questions asked together and the share, put in the tree's own words for the target, APFTarget.
 2. sound: items (i) to (iv). Each question is a positive contraction, each state has a density matrix, questions asked together sum to the unit, and the share is
    the trace of the one times the other.
 3. changes: the events that return just what was there, as the fragment's deterministic processes.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFTarget_TwoReadingsOfSaturationTheClosureReadingAndTheGaussianRationalReadingAndTheStrongTargetHeldToTheClosureReading
import Definitions.Def_APFTarget_TheFarEndsComplexSoundFormTheReadoutAlgebraRepresentedFaithfullyWithEveryEffectInItsImageAndItsImageClosedUnderMultiplicationByI
import Definitions.Def_APFSib_StatesAsFamiliesKeptApartTheShareOfWholeBillsAndQuestionsQuestionsAskedTogetherAndChangesSaidInBills
import Definitions.Def_APFSib_OneEventAfterAnother
import Theorems.Thm_APFSib_the_share_of_whole_bills_that_an_event_returns_on_families_kept_apart_is_a_trace_and_the_bills_say_which_events_are_questions_and_which_are_changes
import Theorems.Thm_APFSib_K5_on_the_rebuilt_occupant_its_four_clauses_together_for_every_event_of_the_fragment_on_a_member_beside_a_reference_of_the_occupants_own_rings

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Kronecker

variable {m n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- **The fragment,** on a member of `n` rings: its states, its questions, its questions asked together, and the share of whole
bills that a question returns on a state. -/
noncomputable def fragment : APFTarget.Fragment where
  St := Kept n
  Ef := Question eps T
  Ms := Asked eps T
  Out M := Fin M.k
  outFin _ := inferInstance
  effectOf M o := ⟨M.N, M.L, M.E o, M.hN, M.hL, fun F => (M.all F).symm ▸ Finset.single_le_sum
    (f := fun o => share eps T M.N M.L (M.E o) F.1) (fun o _ => share_nonneg eps heps T hT M.N M.L M.hN M.hL (M.E o) F) (Finset.mem_univ o)⟩
  weight F q := share eps T q.N q.L q.E F.1

/-- The fragment's changes, as its deterministic processes. -/
noncomputable def changes : APFTarget.Processes (fragment eps heps T hT) where
  Pr := Change eps T
  act p F := ⟨endsKept p.E F.1, (a_change_carries_states_on p.N p.L p.hN p.hL p.E ((the_bills_say eps heps T hT p.N p.L p.hN p.hL p.E).2.1 p.all) F).1⟩

/-- **4. Items (i) to (iv).** Each question is a positive contraction, each state a density matrix, questions asked together
sum to the unit, and the share is the trace rule. -/
noncomputable def sound : APFTarget.SoundRep (fragment eps heps T hT) where
  n := n
  ρ F := rho F.1
  e q := backOf q.N q.L q.E
  effects_pos q := ⟨(pos_iff _).2 (backOf_pos _ _ _), (pos_iff _).2 ((the_bills_say eps heps T hT q.N q.L q.hN q.hL q.E).1.1 q.most)⟩
  states_density F := ⟨(pos_iff _).2 (rho_pos _), rho_trace F⟩
  meas_sum M := by
    have key : backOf M.N M.L (List.ofFn M.E).flatten = 1 := by
      refine (the_bills_say eps heps T hT M.N M.L M.hN M.hL _).2.1 fun F => ?_
      rw [← M.all F, share, List.map_flatten, List.sum_flatten, List.map_map, List.map_ofFn, List.sum_ofFn, Finset.sum_div]
      rfl
    have add : ∀ l : List (Event n), backOf M.N M.L l.flatten = (l.map (backOf M.N M.L)).sum := fun l => by
      induction l with
      | nil => simp [backOf]
      | cons E l ih => rw [List.flatten_cons, backOf_append, ih, List.map_cons, List.sum_cons]
    rw [add, List.map_ofFn, List.sum_ofFn] at key
    exact key
  weight_trace F q := (the_share_is_a_trace eps heps T hT q.N q.L q.hN q.hL q.E F).1

end APFSib.ClosingOnTheOccupant

/-
name: APFBuilder_TheFragmentItsSoundFormItsChangesAndTwoMembersTogetherOnTheAddedUpScore
title: The fragment its sound form its changes and two members together on the added up score
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Results of Sib and the builder already on the tree, said again with a family scored by its members own scores added up (record 276, Auditor 316; after Sibs trial of 23 December and builder/673), 23 December 2026. No landed file is changed. Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 Defined here: fragment, changes, sound, questionOfBoth, together. Each as the tree has it, on the added up score.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheFragmentInTheTargetsWordsItsSoundRepresentationByMatricesAndItsChangesAsProcesses
import Definitions.Def_APFSib_AQuestionOfEachOfTwoMembersAskedTogetherAndTheTwoMembersAsACompositeOfTheirFragments
import Definitions.Def_APFBuilder_AFamilysScoreAsItsMembersOwnScoresAddedUpAndWhatTheEndsSayBuiltOnIt
import Theorems.Thm_APFBuilder_With_a_family_scored_by_its_members_own_scores_added_up_it_is_told_by_its_net_counts_and_the_first_facts_on_scores_shares_and_the_readout_hold_as_they_did

set_option autoImplicit false

section

namespace APFBuilder.AddedUp

open APFSib.ClosingOnTheOccupant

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

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Kronecker TensorProduct

variable {m n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- A question of each, asked together. -/
noncomputable def questionOfBoth (q : Question (n := m) eps (T m)) (q' : Question (n := n) eps (T n)) : Question (n := m * n) eps (T (m * n)) where
  N := q.N * q'.N
  L := q.L * q'.L
  E := eventOfBoth q.E q'.E
  hN := Nat.mul_pos q.hN q'.hN
  hL := Nat.mul_pos q.hL q'.hL
  most := by
    refine (the_bills_say eps heps (T (m * n)) (hT _) _ _ (Nat.mul_pos q.hN q'.hN) (Nat.mul_pos q.hL q'.hL) _).1.2 ?_
    have a := (the_bills_say eps heps (T m) (hT _) q.N q.L q.hN q.hL q.E).1.1 q.most
    have b := (the_bills_say eps heps (T n) (hT _) q'.N q'.L q'.hN q'.hL q'.E).1.1 q'.most
    have one : (1 : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) = APFSib.ClosingOnTheOccupant.both 1 1 := by rw [APFSib.ClosingOnTheOccupant.both, map_one, map_one, mul_one]
    have sm : ∀ A B, (1 : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) - APFSib.ClosingOnTheOccupant.both (m := m) (n := n) A B = APFSib.ClosingOnTheOccupant.both (1 - A) 1 + APFSib.ClosingOnTheOccupant.both A (1 - B) := fun A B => by
      rw [one, APFSib.ClosingOnTheOccupant.both, APFSib.ClosingOnTheOccupant.both, APFSib.ClosingOnTheOccupant.both, APFSib.ClosingOnTheOccupant.both, map_sub, map_sub, map_one, map_one]; noncomm_ring
    rw [backOf_both, sm]
    exact (both_pos a PosSemidef.one).add (both_pos (backOf_pos _ _ _) b)

/-- Two members of one context, as a composite of their fragments. -/
noncomputable def together (m n : ℕ) : APFTarget.Composite where
  A := fragment (n := m) eps heps (T m) (hT m)
  B := fragment (n := n) eps heps (T n) (hT n)
  AB := fragment (n := m * n) eps heps (T (m * n)) (hT (m * n))
  pairSt F G := ⟨pairsKept F.1 G.1, (a_state_of_each_is_a_state_of_both F G).1⟩
  pairEf q q' := questionOfBoth eps heps T hT q q'

end APFBuilder.AddedUp

end

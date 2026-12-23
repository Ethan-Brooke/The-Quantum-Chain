/-
name: APFSib_AQuestionOfEachOfTwoMembersAskedTogetherAndTheTwoMembersAsACompositeOfTheirFragments
title: A question of each of two members asked together, and the two members as a composite of their fragments
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem on the rebuilt occupant, Closet d8a13b846, 22 December 2026, on the author's word to him of 15:37, "It's discharged what's next";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 questionOfBoth: a question of each, asked together, is a question of the context. together: the two members as a composite, in the target's words.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_WhatTwoMembersMakeTogetherTheirStatesAndEventsDoneTogetherAndTheFrameBetweenTheirPairsAndTheContextsRings
import Theorems.Thm_APFSib_states_and_events_of_two_members_of_one_context_have_the_tensor_products_of_their_matrices_and_the_frame_between_them_is_unitary
import Theorems.Thm_APFSib_every_density_every_finite_measurement_and_every_channel_is_approached_by_the_fragments_states_questions_and_changes_so_the_far_end_as_ruled_holds

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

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
    have one : (1 : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) = both 1 1 := by rw [both, map_one, map_one, mul_one]
    have sm : ∀ A B, (1 : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) - both (m := m) (n := n) A B = both (1 - A) 1 + both A (1 - B) := fun A B => by
      rw [one, both, both, both, both, map_sub, map_sub, map_one, map_one]; noncomm_ring
    rw [backOf_both, sm]
    exact (both_pos a PosSemidef.one).add (both_pos (backOf_pos _ _ _) b)

/-- Two members of one context, as a composite of their fragments. -/
noncomputable def together (m n : ℕ) : APFTarget.Composite where
  A := fragment (n := m) eps heps (T m) (hT m)
  B := fragment (n := n) eps heps (T n) (hT n)
  AB := fragment (n := m * n) eps heps (T (m * n)) (hT (m * n))
  pairSt F G := ⟨pairsKept F.1 G.1, (a_state_of_each_is_a_state_of_both F G).1⟩
  pairEf q q' := questionOfBoth eps heps T hT q q'

end APFSib.ClosingOnTheOccupant

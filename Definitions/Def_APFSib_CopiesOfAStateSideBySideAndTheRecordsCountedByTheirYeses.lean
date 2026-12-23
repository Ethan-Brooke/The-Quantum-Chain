/-
name: APFSib_CopiesOfAStateSideBySideAndTheRecordsCountedByTheirYeses
title: Copies of a state side by side, and the records counted by their yeses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem whole on the rebuilt occupant, Closet eeb3f3892, 22 December 2026, on the author's word to him of 16:05, "Let's build closing theorem";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 bin: the binomial numbers. rings, copies: N copies of a state as members of one context. count, nearly: the records with k yeses, and those whose yeses come nearly p of the time.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_AQuestionOfEachOfTwoMembersAskedTogetherAndTheTwoMembersAsACompositeOfTheirFragments
import Definitions.Def_APFSib_WhatTwoMembersMakeTogetherTheirStatesAndEventsDoneTogetherAndTheFrameBetweenTheirPairsAndTheContextsRings
import Theorems.Thm_APFSib_the_closing_theorem_on_the_rebuilt_occupant_Paper_5s_six_items_together_on_members_of_every_number_of_rings_with_the_share_of_whole_bills_as_the_trace_rule
import Theorems.Thm_APFSib_states_and_events_of_two_members_of_one_context_have_the_tensor_products_of_their_matrices_and_the_frame_between_them_is_unitary

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Kronecker

variable {n : ℕ}

/-- The binomial number. -/
noncomputable def bin (p : ℝ) (N k : ℕ) : ℝ := (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)

/-- The rings that `N` copies of `n` rings take, held as members of one context. -/
def rings (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | N + 1 => n * rings n N

/-- `N` copies of a state, side by side in one context. -/
noncomputable def copies (F : Kept n) : (N : ℕ) → Kept (rings n N)
  | 0 => ⟨[[fun _ => false]], _, List.mem_singleton.2 rfl, a_single_preparation_is_not_nothing (n := 1) le_rfl _⟩
  | N + 1 => ⟨pairsKept F.1 (copies F N).1, (a_state_of_each_is_a_state_of_both F (copies F N)).1⟩

/-- The records in which exactly `k` of the `N` copies answered yes: `Y` is the event of a yes, and `Z` of a no. -/
def count (Y Z : Event n) : (N : ℕ) → ℕ → Event (rings n N)
  | 0, 0 => [[[]]]
  | 0, _ + 1 => []
  | N + 1, 0 => eventOfBoth Z (count Y Z N 0)
  | N + 1, k + 1 => eventOfBoth Y (count Y Z N k) ++ eventOfBoth Z (count Y Z N (k + 1))

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- The records in which the yeses came nearly as often as `p`, to closer than `δ`. -/
noncomputable def nearly (Y Z : Event n) (p δ : ℝ) (N : ℕ) : Event (rings n N) :=
  open Classical in ((List.range (N + 1)).filter fun k : ℕ => |(k : ℝ) / N - p| < δ).flatMap (count Y Z N)

end APFSib.ClosingOnTheOccupant

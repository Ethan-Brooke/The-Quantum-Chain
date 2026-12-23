/-
name: APFSEO_TwoFixedListsOfGatesToRefresh
title: Two fixed lists of gates to refresh
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What has to survive a turn?" (Closet apf-seo/time-retaining-phase-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: update, applyList, full, six, fourGates, probe, passes, (an instance). And the test that two opposite starts stay apart.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheStateWithAllGatesBlankAndHistoriesThatShutItOut
import Theorems.Thm_APFSEO_A_crossing_is_safe_exactly_when_it_wakes_the_ring_and_leaves_no_way_to_the_state_with_all_eight_gates_blank_so_shutting_out_that_one_state_gives_the_count_of_knocks

set_option autoImplicit false

namespace PhaseRetention

open CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

/-- The same set of gates is asked to refresh in both trials. A gate
    already at its value makes no change. -/
def update (q : Fin 8 → Bool) (x : St) : St :=
  (x.1, fun i => if q i then eightStep x.1 x.2 i else x.2 i)

def applyList (l : List (Fin 8 → Bool)) (x : St) : St :=
  l.foldl (fun z q => update q z) x

def full : Fin 8 → Bool := fun _ => true

def six : Fin 8 → Bool := fun i => decide (i.val < 6)

def fourGates : Fin 8 → Bool := fun i => decide (i.val < 2 ∨ i.val = 4 ∨ i.val = 5)

def probe (b : Bool) : List (Fin 8 → Bool) :=
  if b then [six,full,full,full] else [fourGates,six,full]

def passes (x : St) := ∀ b : Bool, applyList (probe b) x ≠ applyList (probe b) (twin x)

instance (x : St) : Decidable (passes x) := by unfold passes; infer_instance

end PhaseRetention

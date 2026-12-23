/-
name: APFSEO_TheLoopOfTwoStatesWithAllGatesAlikeAndTheWaysOutOfIt
title: The loop of two states with all gates alike and the ways out of it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What has to survive a turn?" (Closet apf-seo/time-retaining-phase-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: loopStart, darkAt, phase, inLoop, (an instance), exitMask, exitList, exitState. Blank, and one round on.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ACrossingThatWakesAnInputGateAndPassesTheTwoOrders
import Theorems.Thm_APFSEO_If_a_crossing_is_allowed_only_when_it_wakes_a_gate_at_the_input_and_passes_the_two_orders_every_history_left_alone_settles_to_its_count_of_knocks

set_option autoImplicit false

namespace PhaseRetention

open CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

open APFSib.Basement (ReEnters)

/-- Four full refreshes after crossing back at the first opportunity. -/
def loopStart (z : St) := applyList (List.replicate 4 full) (again z 1)

def darkAt (a : Bool) : St := (a,dark)

def phase (a : Bool) : St := if a then refresh (darkAt a) else darkAt a

def inLoop (x : St) := x = darkAt x.1 ∨ x = refresh (darkAt x.1)

instance (x : St) : Decidable (inLoop x) := by unfold inLoop; infer_instance

/-- Either physical sign can still be prepared by choosing a different
    exit. The choice is made after coalescence. -/
def exitMask (b : Bool) : Fin 8 → Bool := fun i =>
  if b then decide (i.val = 2 ∨ i.val = 6) else decide (i.val = 3 ∨ i.val = 7)

def exitList (b : Bool) := exitMask b :: List.replicate 4 full

def exitState (a b : Bool) : St := if a then (if b then z2 else z0) else (if b then z1 else z3)

end PhaseRetention

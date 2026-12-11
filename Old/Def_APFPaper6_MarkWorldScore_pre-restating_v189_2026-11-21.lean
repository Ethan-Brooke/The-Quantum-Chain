/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_MarkWorldScore
title: K1's score for the two sides of a mark, on the source data of the place with three marks; and the turn as a map of raw states
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The pull-back seat's Def_APFPaper5_K1_SourcePartyScore (sourcePartyScore: K1's
 score on source data, the total cost of the records both distinctions are party to), carried into this
 tree with its bytes unchanged. This seat's Def_APFPaper6_MarkWorldSourceData.
status: SUPPLIED. Names for use in
 Thm_APFPaper6_the_mark_world_meets_K1_on_its_own_records_and_the_turn_is_a_hold. Supplied: that a
 record costs one unit in K1's score, as it does in the bill.
statement: sideScore is K1's score on the source data of a context, for the two distinctions of its
 mark, at one unit a record. readDist reads a distinction on a raw state. turnOnce is the turn to the
 next axis as a map of raw states, and turnRound is three of them.
-/
import Definitions.Def_APFPaper6_MarkWorldSourceData
import Definitions.Def_APFPaper5_K1_SourcePartyScore

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

/-- K1's score on the source data of a context, for the two distinctions of its mark, at one unit a
record. -/
noncomputable def sideScore (g : Fin 3) : Bool → Bool → ℝ :=
  APFPaper5.K1.sourcePartyScore (fun _ : Rc => (1 : ℝ)) (maint g) (suff g) (uses g) (dd g)

/-- A distinction read on a raw state. -/
def readDist (g : Fin 3) : Dist g → St → Bool := fun d x => d.val x

/-- The turn to the next axis, as a map of raw states. -/
def turnOnce (x : St) : St := (x.1, relay x.2)

/-- Three turns, as a map of raw states: a round of the three axes. -/
def turnRound (x : St) : St := (x.1, relay (relay (relay x.2)))

end APFPaper6.MarkWorld

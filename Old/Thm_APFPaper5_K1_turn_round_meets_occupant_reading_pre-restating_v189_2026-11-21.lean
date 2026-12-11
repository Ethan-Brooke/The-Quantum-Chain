/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_K1_turn_round_meets_occupant_reading
title: The whole-region turn, started from a record held on one side throughout, meets "one opposition away" and "reaches the opposite", in a region of any size
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: ordinary mathematics on Def_APFPaper5_K1_TurnRound and Def_APFPaper5_K1_MovesAtOccupant (the
 author's ruling of 2026-11-14 15:41 HST, RULING_moves_said_of_the_occupant_2026-11-14). Paper 5 Supplement
 v7.33:3559-3564 (finite-resolution orbit cover). FOUNDATION_INPUTS is not consumed.
consumes_inputs: none.
named_hypotheses: none. The map is supplied.
statement: (turnRound_meets_the_occupant_reading) for every number of distinctions n = m + 1 and either
 uniform record, turnRound takes the record one opposition away, and its history reaches the opposite record
 (after n steps).
reading: the two hypotheses of Thm_APFPaper5_K1_occupant_history are met together by a rearrangement with
 one turn-over, so those theorems are not empty in any region.
not_claimed: that this map is an admitted hold of any interface. For two distinctions it is the quarter turn
 that World Q admits (Thm_APFPaper5_Worlds_holds_on_four_states); no world meeting the eight declared forms
 has been built for more.
-/
import Definitions.Def_APFPaper5_K1_MovesAtOccupant
import Theorems.Thm_APFPaper5_K1_turn_round_resolution

set_option autoImplicit false
namespace APFPaper5.K1

theorem turnRound_meets_the_occupant_reading (m : ℕ) (b : Bool) :
    MovesOneAwayAt (turnRound m) (fun _ => b) ∧ ReachesOpposite (turnRound m) (fun _ => b) := by
  refine ⟨?_, ⟨m + 1, turnRound_half_way m b⟩⟩
  have h := turnRound_carries_out m b 1 (by omega)
  show overlapOn Finset.univ (fun _ : Fin (m + 1) => b) (turnRound m (fun _ => b))
    = ((Finset.univ : Finset (Fin (m + 1))).card : ℝ) - 2
  rw [Finset.card_univ, Fintype.card_fin]
  have h' : overlapOn Finset.univ (fun _ : Fin (m + 1) => b) (turnRound m (fun _ => b))
      = (m : ℝ) + 1 - 2 * ((1 : ℕ) : ℝ) := h
  rw [h']
  push_cast
  ring

end APFPaper5.K1

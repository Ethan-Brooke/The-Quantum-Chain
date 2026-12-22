/-
name: APFBuilder_HeldRingsMadeOfMarksTheOriginalMemoryAsTwoOfThemAndWhatItIsForWiresToRunAHold
title: Held rings made of marks, the original memory as two of them, and what it is for wires to run a hold
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 21 December 2026 (MSG builder 610), on the author's "yes" of 22:27 (record 250) and
 Sib 656 to 658; research, carried under record 196.
status: definitions only.
statement: in words.
 1. ofMarks: held rings made of marks, any number in one context. A hold takes the marks of one ring to another, as drawn, with as
    many of the original knocks as it says.
 2. ringsOf, DrawnAs: the original memory at rest as two rings. oneKnock, kn, exchangeHold, exchangeWire: one ring's knock and the
    exchange, as holds and as a wire. runAll, IsRunByWires: a list of wires, and a hold that one runs.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFMark_Spencer_Browns_modulator_as_wires_of_one_context_a_knock_is_the_feed_back_and_four_steps_of_the_ring_and_under_a_side_held_by_its_record_the_quarter_turn_runs_on_with_no_side_changed
import Theorems.Thm_APFMark_two_modulators_in_one_context_each_places_part_runs_as_the_one_modulator_context_the_two_knocks_commute_and_the_carriers_records_see_only_the_difference_of_the_two_counts
import Theorems.Thm_APFOccupant_a_held_rings_own_distinctions_are_two_its_four_held_states_are_told_apart_by_marks_3_and_7_and_by_no_one_mark
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring
import Theorems.Thm_APFPaper5_K1_a_settled_state_of_Spencer_Browns_modulator_is_fixed_by_its_two_outputs_and_on_Sibs_tallies_what_the_number_does_not_see_is_ways_tallied_with_their_reverses
import Definitions.Def_APFBuilder_AHeldRingDrawnInMarksItsTwoOutputsAndItsKnock
import Theorems.Thm_APFBuilder_a_held_ring_drawn_in_marks_has_marks_3_and_7_as_its_outputs_the_original_knock_keeps_it_held_and_turns_them_a_quarter_and_every_two_outputs_are_met

set_option autoImplicit false

namespace APFBuilder.OccupantRebuilt

open LawsOfForm APFPaper1.Continuation APFB06 APFMark.Inside APFMark.Wired

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFSib.HeldRingWorld (Hold Rd which_ring_is_read_against_is_a_name holds_respect_the_common_knock)

/-- **13. Held rings made of marks,** any number in one context. A hold takes the marks of ring `σ r` to ring `r`, as they
are drawn, with as many of the original knocks as it says. -/
noncomputable def ofMarks : Made where
  X g := Fin (g + 1) → MarkRing
  outs _ x p := outR (x p.1) p.2
  act _ h x r := knockR^[knocksOf (h.b r) (h.c r)] (x (h.σ r))
  acts g h x := by
    funext p
    exact outR_knocks (x (h.σ p.1)) (h.b p.1) (h.c p.1) p.2
  every g o := by
    choose z h using fun r => every_two_outputs_are_met (o (r, false)) (o (r, true))
    refine ⟨z, funext fun p => ?_⟩
    obtain ⟨r, b⟩ := p
    cases b
    · exact (h r).1
    · exact (h r).2

/-- The original memory of two modulators, both at rest, as a state of two rings made of marks. -/
def ringsOf (z : APFMark.Inside.St twoModulators) (h0 : APFPaper5.K1.SideAndRing.held (readsCell (firstOf z)))
    (h1 : APFPaper5.K1.SideAndRing.held (readsCell (secondOf z))) : ofMarks.X 1 :=
  fun r => if r = 0 then ⟨firstOf z, h0⟩ else ⟨secondOf z, h1⟩

/-- One knock of one ring, as a hold. -/
def oneKnock {n : ℕ} (k : Fin n) : Hold n := ⟨1, fun r => decide (r = k), fun r => decide (r = k)⟩

/-- The two places exchanged, cell for cell, as one wire of the original context. -/
def exchangeWire : Wire twoModulators.dims :=
  (fun i => .var (1 - i.val), fun j => .var (2 + if j.val < 9 then j.val + 9 else j.val - 9))

/-- The two rings exchanged, as a hold. -/
def exchangeHold : Hold 2 := ⟨Equiv.swap 0 1, fun _ => false, fun _ => false⟩

/-- A list of wires of the original context, run one after another. -/
def runAll (L : List (Wire twoModulators.dims)) (z : APFMark.Inside.St twoModulators) : APFMark.Inside.St twoModulators :=
  L.foldl (fun s w => runWire twoModulators.dims w s) z

/-- The memory `z` of the original context, both rings at rest, is the state `x` of two rings, drawn form for drawn form. -/
def DrawnAs (z : APFMark.Inside.St twoModulators) (x : ofMarks.X 1) : Prop := ∃ k0 k1, ringsOf z k0 k1 = x

/-- A step on the states of two rings is run by a list of the original wires, whatever memory at rest it starts from. -/
def IsRunByWires (f : ofMarks.X 1 → ofMarks.X 1) : Prop :=
  ∃ L : List (Wire twoModulators.dims), ∀ z x, DrawnAs z x → DrawnAs (runAll L z) (f x)

/-- One knock of ring `k`, on the states. -/
def kn (k : Fin 2) (x : ofMarks.X 1) : ofMarks.X 1 := fun r => if r = k then knockR (x r) else x r

end APFBuilder.OccupantRebuilt

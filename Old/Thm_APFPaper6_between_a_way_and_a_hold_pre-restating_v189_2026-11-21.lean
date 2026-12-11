/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_between_a_way_and_a_hold
title: A wave joined to its mirror partner by a turn in place: with no turn each goes its own way; with a full quarter turn every number is reversed after two cycles and back after four, whatever the wave; and the weight is kept at every turn
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_JoinedHands (pass 77); Def_APFPaper6_TurnRule3 (the weight of a four-part number,
 pass 61). The author's "Proceed" of 2026-11-19 16:32 HST, to this seat's "Next I would look for what on
 file could make the number turn in place."
consumes_inputs: none.
statement: joinPair c s A B is a cycle on a wave (A) and on a partner (B), then the two joined by c and s
 with a turn about the last axis (pass 77). Here B is the mirror of A.
 (with_no_turn_a_wave_and_its_partner_each_go_their_own_way) with c one and s nothing, the wave is
 multiplied by A and the partner by B, and neither sees the other.
 (the_weight_of_a_joined_pair_is_kept) the weights of the two numbers after, added, are c squared and s
 squared, times the weight of A, times the weights of the two numbers before, added.
 (a_full_quarter_turn_in_place_reverses_in_two_cycles) with c nothing and s one, two cycles multiply both
 numbers by minus the weight of A, whatever A is.
 (a_full_quarter_turn_in_place_returns_in_four_cycles) and four cycles multiply both by the weight of A
 squared.
reading: with a full quarter turn in place each cycle the pair goes to its opposite in two cycles and is
 back in four, at every wave length, so nothing is carried anywhere. That is what a hold does to the
 occupant in passes 42, 47 and 48 (to the opposite in two steps, back in four). With no turn the wave is
 a way at the full rate. A turn between the two is the lead of pass 77. The reading is by hand.
not_claimed: that a way's number turns in place; that the turn in place here is the hold of passes 42 to
 48 (those are typed on records and on the turn world, not on a grid); the alternating pattern; anything
 about mass.
-/
import Definitions.Def_APFPaper6_JoinedHands
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem with_no_turn_a_wave_and_its_partner_each_go_their_own_way (A B : Num4) (ψ : Num4 × Num4) :
    joinPair 1 0 A B ψ = (qmul A ψ.1, qmul B ψ.2) := by
  ext <;> simp only [joinPair, qmul, nadd, nscale] <;> ring

theorem the_weight_of_a_joined_pair_is_kept (c s : ℤ) (A : Num4) (ψ : Num4 × Num4) :
    weight (joinPair c s A (mirrorZ A) ψ).1 + weight (joinPair c s A (mirrorZ A) ψ).2 =
      (c ^ 2 + s ^ 2) * weight A * (weight ψ.1 + weight ψ.2) := by
  simp only [joinPair, mirrorZ, weight, qmul, nadd, nscale]
  ring

theorem a_full_quarter_turn_in_place_reverses_in_two_cycles (A : Num4) (ψ : Num4 × Num4) :
    joinPair 0 1 A (mirrorZ A) (joinPair 0 1 A (mirrorZ A) ψ) =
      (nscale (-(weight A)) ψ.1, nscale (-(weight A)) ψ.2) := by
  ext <;> simp only [joinPair, mirrorZ, weight, qmul, nadd, nscale] <;> ring

theorem a_full_quarter_turn_in_place_returns_in_four_cycles (A : Num4) (ψ : Num4 × Num4) :
    joinPair 0 1 A (mirrorZ A) (joinPair 0 1 A (mirrorZ A)
        (joinPair 0 1 A (mirrorZ A) (joinPair 0 1 A (mirrorZ A) ψ))) =
      (nscale (weight A ^ 2) ψ.1, nscale (weight A ^ 2) ψ.2) := by
  rw [a_full_quarter_turn_in_place_reverses_in_two_cycles,
    a_full_quarter_turn_in_place_reverses_in_two_cycles]
  ext <;> simp only [nscale] <;> ring

end APFPaper6.TurnRule3

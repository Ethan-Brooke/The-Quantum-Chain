/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_a_turn_in_place_there_and_back
title: A wave joined to its mirror partner by a turn in place made one way after one cycle and the other way after the next: a wave of no wave number is left as it was; a full quarter turn leaves every wave as it was; and two such rounds obey one rule
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_JoinedHands (pass 77); Def_APFPaper6_TurnRule3 (the weight of a four-part number,
 pass 61). The author's "Proceed" of 2026-11-19 18:37 HST, to this seat's "Next I would put a patch of
 holding places on the grid and test two things".
consumes_inputs: none.
statement: joinPair c s A B is a cycle on a wave (A) and on a partner (B), then the two joined by c and s
 with a turn about the last axis (pass 77); with minus s the turn is the other way. Here B is the mirror
 of A. A round is a cycle with the turn one way, then a cycle with the turn the other way.
 (a_turn_there_and_back_leaves_a_wave_of_no_wave_number_as_it_was) if A has only a plain part a, a round
 multiplies both numbers by c squared and s squared, times a squared: nothing is turned.
 (a_full_quarter_turn_there_and_back_leaves_every_wave_as_it_was) with c nothing and s one, a round
 multiplies both numbers by the weight of A, whatever A is.
 (a_round_there_and_back_written_out) a round, written out: each number is multiplied by one four-part
 number and has the other, multiplied by a second, added to it; the two are given in full.
 (two_rounds_of_a_turn_there_and_back) two rounds are twice K times one round, less N squared times no
 round, where N is c squared and s squared, times the weight of A, and K is twice c squared times the
 plain part of A squared, less c squared less s squared, times the weight of A.
reading: with sizes one, K is the cosine of the turn a round makes. By hand it gives: the sine of half
 that turn is the cosine of the joining turn times the sine of the wave's own turn in a cycle. So a wave
 of no wave number does not turn at all, where a steady turn turns it (pass 77), and every long wave
 goes at the full rate times the cosine of the joining turn. The reading is by hand and by machine.
not_claimed: that a way's number turns in place, there and back or otherwise; that places near something
 held do this to passing ways; anything about gravity. The joining is supplied.
-/
import Definitions.Def_APFPaper6_JoinedHands
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem a_turn_there_and_back_leaves_a_wave_of_no_wave_number_as_it_was (c s a : ℤ)
    (ψ : Num4 × Num4) :
    joinPair c (-s) ⟨a, 0, 0, 0⟩ (mirrorZ ⟨a, 0, 0, 0⟩)
        (joinPair c s ⟨a, 0, 0, 0⟩ (mirrorZ ⟨a, 0, 0, 0⟩) ψ) =
      (nscale ((c ^ 2 + s ^ 2) * a ^ 2) ψ.1, nscale ((c ^ 2 + s ^ 2) * a ^ 2) ψ.2) := by
  ext <;> simp only [joinPair, mirrorZ, qmul, nadd, nscale] <;> ring

theorem a_full_quarter_turn_there_and_back_leaves_every_wave_as_it_was (A : Num4)
    (ψ : Num4 × Num4) :
    joinPair 0 (-1) A (mirrorZ A) (joinPair 0 1 A (mirrorZ A) ψ) =
      (nscale (weight A) ψ.1, nscale (weight A) ψ.2) := by
  ext <;> simp only [joinPair, mirrorZ, weight, qmul, nadd, nscale] <;> ring

theorem a_round_there_and_back_written_out (c s : ℤ) (A : Num4) (ψ : Num4 × Num4) :
    joinPair c (-s) A (mirrorZ A) (joinPair c s A (mirrorZ A) ψ) =
      (nadd
          (qmul ⟨c ^ 2 * (A.r ^ 2 - A.x ^ 2 - A.y ^ 2 - A.z ^ 2) +
              s ^ 2 * (A.r ^ 2 + A.x ^ 2 + A.y ^ 2 + A.z ^ 2),
            2 * c ^ 2 * A.r * A.x, 2 * c ^ 2 * A.r * A.y, 2 * c ^ 2 * A.r * A.z⟩ ψ.1)
          (qmul ⟨-(2 * c * s * A.r * A.z), 2 * c * s * A.r * A.y, -(2 * c * s * A.r * A.x),
            2 * c * s * (A.x ^ 2 + A.y ^ 2 + A.z ^ 2)⟩ ψ.2),
        nadd
          (qmul ⟨c ^ 2 * (A.r ^ 2 - A.x ^ 2 - A.y ^ 2 - A.z ^ 2) +
              s ^ 2 * (A.r ^ 2 + A.x ^ 2 + A.y ^ 2 + A.z ^ 2),
            2 * c ^ 2 * A.r * A.x, 2 * c ^ 2 * A.r * A.y, -(2 * c ^ 2 * A.r * A.z)⟩ ψ.2)
          (qmul ⟨2 * c * s * A.r * A.z, 2 * c * s * A.r * A.y, -(2 * c * s * A.r * A.x),
            2 * c * s * (A.x ^ 2 + A.y ^ 2 + A.z ^ 2)⟩ ψ.1)) := by
  ext <;> simp only [joinPair, mirrorZ, qmul, nadd, nscale] <;> ring

theorem two_rounds_of_a_turn_there_and_back (c s : ℤ) (A : Num4) (ψ : Num4 × Num4) :
    (joinPair c (-s) A (mirrorZ A) (joinPair c s A (mirrorZ A)
        (joinPair c (-s) A (mirrorZ A) (joinPair c s A (mirrorZ A) ψ)))).1 =
        nadd
          (nscale (2 * (2 * c ^ 2 * A.r ^ 2 - (c ^ 2 - s ^ 2) * weight A))
            (joinPair c (-s) A (mirrorZ A) (joinPair c s A (mirrorZ A) ψ)).1)
          (nscale (-(((c ^ 2 + s ^ 2) * weight A) ^ 2)) ψ.1) ∧
      (joinPair c (-s) A (mirrorZ A) (joinPair c s A (mirrorZ A)
        (joinPair c (-s) A (mirrorZ A) (joinPair c s A (mirrorZ A) ψ)))).2 =
        nadd
          (nscale (2 * (2 * c ^ 2 * A.r ^ 2 - (c ^ 2 - s ^ 2) * weight A))
            (joinPair c (-s) A (mirrorZ A) (joinPair c s A (mirrorZ A) ψ)).2)
          (nscale (-(((c ^ 2 + s ^ 2) * weight A) ^ 2)) ψ.2) := by
  simp only [a_round_there_and_back_written_out]
  constructor <;> ext <;> simp only [weight, qmul, nadd, nscale] <;> ring

end APFPaper6.TurnRule3

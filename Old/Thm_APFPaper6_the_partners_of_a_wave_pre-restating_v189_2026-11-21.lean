/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_partners_of_a_wave
title: With the axes taken there and back, a wave with a quarter turn more a hop along an axis is carried as a mirror of the wave; the middle axis is the one that changes the hand; and a wave joined to its mirror partner by a turn about the mirror's axis obeys one rule for two cycles
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_JoinedHands; Def_APFPaper6_LongWaves3 (pass 65); Def_APFPaper6_TurnRule3 (pass 61).
 The author's "Proceed." of 2026-11-19 15:10 HST, to this seat's "I would take the mirror partners first."
consumes_inputs: none.
statement: a record along an axis, on a wave, is stood for by a number with a plain part c and a part s
 along that axis; a quarter turn more a hop along that axis makes it the number with plain part minus s
 and part c. The cycle is the six numbers multiplied there and back, first axis, middle axis, last axis
 twice, middle axis, first axis.
 (a_quarter_turn_more_along_the_last_axis_reverses_the_cycle) the cycle is reversed and nothing else.
 (a_quarter_turn_more_along_the_middle_axis_is_the_mirror_cycle_reversed) the cycle is that of the wave
 with its wave number along the last axis reversed, reversed.
 (a_quarter_turn_more_along_the_first_axis_is_the_cycle_turned_half_round_reversed) the cycle is that of
 the wave with its wave numbers along the middle and the last axis both reversed, reversed.
 (a_quarter_turn_more_along_the_middle_and_the_last_axis_is_the_mirror_cycle,
 a_quarter_turn_more_along_the_first_and_the_middle_axis_is_the_mirror_cycle) with a quarter turn more
 along two axes of which one is the middle axis, the cycle is the mirror cycle and is not reversed.
 (the_mirror_cycle_is_the_cycle_with_its_last_part_reversed) the mirror cycle in the last axis is the
 cycle with its last part reversed. (the_mirror_is_the_number_undone_and_turned_about_the_last_axis) for
 any four-part number, the unit of the last axis times the number's conjugate is the mirror times that
 unit. (two_cycles_of_a_wave_joined_to_its_mirror) join a wave to its mirror partner as in joinPair.
 Then two cycles are twice c times the plain part of the wave's number times one cycle, less c squared
 and s squared times the weight of that number times no cycle.
reading: a mirror of a wave in one axis is the wave of the other hand; in two axes it is the wave turned
 half round, of the same hand. So the partners of the other hand are those with a quarter turn more
 along the middle axis. With sizes one, the last theorem says the turn a cycle makes has for its cosine
 c times the wave's own: at no wave number the number still turns. Both readings are by hand and are not
 in this file.
not_claimed: that a way's number turns in place, or that it does so by a pattern that alternates from
 place to place: the joining is supplied. That the pair of numbers in joinPair is what such a pattern
 does to a wave and its partner: by hand and by machine, not typed. Anything about mass. Anything about
 the hand of a partner as a typed statement. Round and round.
-/
import Definitions.Def_APFPaper6_JoinedHands
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem a_quarter_turn_more_along_the_last_axis_reverses_the_cycle (cx sx cy sy cz sz : ℤ) :
    qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨cy, 0, sy, 0⟩ (qmul ⟨-sz, 0, 0, cz⟩ (qmul ⟨-sz, 0, 0, cz⟩
        (qmul ⟨cy, 0, sy, 0⟩ ⟨cx, sx, 0, 0⟩)))) =
      nscale (-1) (qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨cy, 0, sy, 0⟩ (qmul ⟨cz, 0, 0, sz⟩ (qmul ⟨cz, 0, 0, sz⟩
        (qmul ⟨cy, 0, sy, 0⟩ ⟨cx, sx, 0, 0⟩))))) := by
  ext <;> simp only [qmul, nscale] <;> ring

theorem a_quarter_turn_more_along_the_middle_axis_is_the_mirror_cycle_reversed
    (cx sx cy sy cz sz : ℤ) :
    qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨-sy, 0, cy, 0⟩ (qmul ⟨cz, 0, 0, sz⟩ (qmul ⟨cz, 0, 0, sz⟩
        (qmul ⟨-sy, 0, cy, 0⟩ ⟨cx, sx, 0, 0⟩)))) =
      nscale (-1) (qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨cy, 0, sy, 0⟩ (qmul ⟨cz, 0, 0, -sz⟩ (qmul ⟨cz, 0, 0, -sz⟩
        (qmul ⟨cy, 0, sy, 0⟩ ⟨cx, sx, 0, 0⟩))))) := by
  ext <;> simp only [qmul, nscale] <;> ring

theorem a_quarter_turn_more_along_the_first_axis_is_the_cycle_turned_half_round_reversed
    (cx sx cy sy cz sz : ℤ) :
    qmul ⟨-sx, cx, 0, 0⟩ (qmul ⟨cy, 0, sy, 0⟩ (qmul ⟨cz, 0, 0, sz⟩ (qmul ⟨cz, 0, 0, sz⟩
        (qmul ⟨cy, 0, sy, 0⟩ ⟨-sx, cx, 0, 0⟩)))) =
      nscale (-1) (qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨cy, 0, -sy, 0⟩ (qmul ⟨cz, 0, 0, -sz⟩ (qmul ⟨cz, 0, 0, -sz⟩
        (qmul ⟨cy, 0, -sy, 0⟩ ⟨cx, sx, 0, 0⟩))))) := by
  ext <;> simp only [qmul, nscale] <;> ring

theorem a_quarter_turn_more_along_the_middle_and_the_last_axis_is_the_mirror_cycle
    (cx sx cy sy cz sz : ℤ) :
    qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨-sy, 0, cy, 0⟩ (qmul ⟨-sz, 0, 0, cz⟩ (qmul ⟨-sz, 0, 0, cz⟩
        (qmul ⟨-sy, 0, cy, 0⟩ ⟨cx, sx, 0, 0⟩)))) =
      qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨cy, 0, sy, 0⟩ (qmul ⟨cz, 0, 0, -sz⟩ (qmul ⟨cz, 0, 0, -sz⟩
        (qmul ⟨cy, 0, sy, 0⟩ ⟨cx, sx, 0, 0⟩)))) := by
  ext <;> simp only [qmul] <;> ring

theorem a_quarter_turn_more_along_the_first_and_the_middle_axis_is_the_mirror_cycle
    (cx sx cy sy cz sz : ℤ) :
    qmul ⟨-sx, cx, 0, 0⟩ (qmul ⟨-sy, 0, cy, 0⟩ (qmul ⟨cz, 0, 0, sz⟩ (qmul ⟨cz, 0, 0, sz⟩
        (qmul ⟨-sy, 0, cy, 0⟩ ⟨-sx, cx, 0, 0⟩)))) =
      qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨cy, 0, -sy, 0⟩ (qmul ⟨cz, 0, 0, sz⟩ (qmul ⟨cz, 0, 0, sz⟩
        (qmul ⟨cy, 0, -sy, 0⟩ ⟨cx, sx, 0, 0⟩)))) := by
  ext <;> simp only [qmul] <;> ring

theorem the_mirror_cycle_is_the_cycle_with_its_last_part_reversed (cx sx cy sy cz sz : ℤ) :
    qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨cy, 0, sy, 0⟩ (qmul ⟨cz, 0, 0, -sz⟩ (qmul ⟨cz, 0, 0, -sz⟩
        (qmul ⟨cy, 0, sy, 0⟩ ⟨cx, sx, 0, 0⟩)))) =
      mirrorZ (qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨cy, 0, sy, 0⟩ (qmul ⟨cz, 0, 0, sz⟩ (qmul ⟨cz, 0, 0, sz⟩
        (qmul ⟨cy, 0, sy, 0⟩ ⟨cx, sx, 0, 0⟩))))) := by
  ext <;> simp only [qmul, mirrorZ] <;> ring

theorem the_mirror_is_the_number_undone_and_turned_about_the_last_axis (A : Num4) :
    qmul (⟨0, 0, 0, 1⟩ : Num4) (qconj A) = qmul (mirrorZ A) (⟨0, 0, 0, 1⟩ : Num4) := by
  ext <;> simp only [qmul, qconj, mirrorZ] <;> ring

theorem two_cycles_of_a_wave_joined_to_its_mirror (c s : ℤ) (A : Num4) (ψ : Num4 × Num4) :
    (joinPair c s A (mirrorZ A) (joinPair c s A (mirrorZ A) ψ)).1 =
        nadd (nscale (2 * c * A.r) (joinPair c s A (mirrorZ A) ψ).1)
          (nscale (-((c ^ 2 + s ^ 2) * (A.r ^ 2 + A.x ^ 2 + A.y ^ 2 + A.z ^ 2))) ψ.1) ∧
      (joinPair c s A (mirrorZ A) (joinPair c s A (mirrorZ A) ψ)).2 =
        nadd (nscale (2 * c * A.r) (joinPair c s A (mirrorZ A) ψ).2)
          (nscale (-((c ^ 2 + s ^ 2) * (A.r ^ 2 + A.x ^ 2 + A.y ^ 2 + A.z ^ 2))) ψ.2) := by
  constructor <;> ext <;> simp only [joinPair, mirrorZ, qmul, nadd, nscale] <;> ring

end APFPaper6.TurnRule3

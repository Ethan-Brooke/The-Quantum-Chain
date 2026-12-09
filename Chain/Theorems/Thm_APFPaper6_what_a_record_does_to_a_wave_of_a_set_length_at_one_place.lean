/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_what_a_record_does_to_a_wave_of_a_set_length_at_one_place
title: On a wave whose multipliers have size one, with no field on the hops, a record acts at one place: the table, then each heading's number times the multiplier of its axis, the heading forward by the mirror of the multiplier and the heading back by the multiplier itself
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 17:18 HST: "complete steps 1-5". A direction; no ruling.
 Def_APFPaper6_AWaveOfASetLength (this pass), SUPPLIED.
consumes_inputs: none.
statement: (a_number_times_a_multiplier_of_size_one_and_then_its_mirror_is_the_number) for numbers a
 and w with the four squares of w adding to one: a times w times the mirror of w is a.
 (one_hop_back_a_wave_is_itself_times_the_mirror_of_the_multiplier) for a wave whose three
 multipliers have size one: the pattern one hop back along an axis is the pattern at the place
 times the mirror of that axis's multiplier, on the far side.
 (what_a_record_does_to_a_wave_at_one_place) for such a wave, any table and one on every hop: the
 record done to the wave, at a place, has along the heading forward on each axis the table's number
 for that heading, of the wave one hop back; and along the heading back, of the wave one hop on;
 and those are the wave at the place times the mirror of the multiplier, and times the multiplier.
reading: with this a wave's turn in a record, and so in a cycle, is a sum at one place. It is the
 typed form of "a record along an axis multiplies the wave's number by a cosine and a sine" for
 the waves the grid world's whole numbers hold: a quarter turn, a half turn or no turn a hop.
not_claimed: the turn of a wave in a cycle, its rate, the long waves or the hands as typed
 statements: those are still to be worked out from this at one place. A wave of any other length.
 Anything with a field other than one on every hop. That the rule on file is the ledger's rule. A
 chance. Born.
-/
import Definitions.Def_APFPaper6_AWaveOfASetLength
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem a_number_times_a_multiplier_of_size_one_and_then_its_mirror_is_the_number
    (a w : Num4) (hw : w.r * w.r + w.x * w.x + w.y * w.y + w.z * w.z = 1) :
    qmul (qmul a w) (qconj w) = a := by
  refine Num4.ext ?_ ?_ ?_ ?_ <;> simp only [qmul, qconj]
  · linear_combination a.r * hw
  · linear_combination a.x * hw
  · linear_combination a.y * hw
  · linear_combination a.z * hw

theorem one_hop_back_a_wave_is_itself_times_the_mirror_of_the_multiplier
    (wx wy wz : Num4) (ψ : V3 → Headings6) (hψ : IsWave wx wy wz ψ)
    (hx1 : wx.r * wx.r + wx.x * wx.x + wx.y * wx.y + wx.z * wx.z = 1)
    (hy1 : wy.r * wy.r + wy.x * wy.x + wy.y * wy.y + wy.z * wy.z = 1)
    (hz1 : wz.r * wz.r + wz.x * wz.x + wz.y * wz.y + wz.z * wz.z = 1) (x : V3) :
    ψ ⟨x.x - 1, x.y, x.z⟩ = h6rmul (ψ x) (qconj wx) ∧
      ψ ⟨x.x, x.y - 1, x.z⟩ = h6rmul (ψ x) (qconj wy) ∧
      ψ ⟨x.x, x.y, x.z - 1⟩ = h6rmul (ψ x) (qconj wz) := by
  obtain ⟨hx, hy, hz⟩ := hψ
  have bx := hx ⟨x.x - 1, x.y, x.z⟩
  have by' := hy ⟨x.x, x.y - 1, x.z⟩
  have bz := hz ⟨x.x, x.y, x.z - 1⟩
  simp only [sub_add_cancel] at bx by' bz
  refine ⟨?_, ?_, ?_⟩
  · rw [bx]; ext <;> simp only [h6rmul, a_number_times_a_multiplier_of_size_one_and_then_its_mirror_is_the_number _ _ hx1]
  · rw [by']; ext <;> simp only [h6rmul, a_number_times_a_multiplier_of_size_one_and_then_its_mirror_is_the_number _ _ hy1]
  · rw [bz]; ext <;> simp only [h6rmul, a_number_times_a_multiplier_of_size_one_and_then_its_mirror_is_the_number _ _ hz1]

theorem what_a_record_does_to_a_wave_at_one_place
    (tab : Headings6 → Headings6) (wx wy wz : Num4) (ψ : V3 → Headings6) (hψ : IsWave wx wy wz ψ)
    (hx1 : wx.r * wx.r + wx.x * wx.x + wx.y * wx.y + wx.z * wx.z = 1)
    (hy1 : wy.r * wy.r + wy.x * wy.x + wy.y * wy.y + wy.z * wy.z = 1)
    (hz1 : wz.r * wz.r + wz.x * wz.x + wz.y * wz.y + wz.z * wz.z = 1) (x : V3) :
    fieldStepG tab oneOnEveryHop ψ x =
      ⟨(tab (h6rmul (ψ x) (qconj wx))).px, (tab (h6rmul (ψ x) wx)).mx,
        (tab (h6rmul (ψ x) (qconj wy))).py, (tab (h6rmul (ψ x) wy)).my,
        (tab (h6rmul (ψ x) (qconj wz))).pz, (tab (h6rmul (ψ x) wz)).mz⟩ := by
  obtain ⟨b1, b2, b3⟩ :=
    one_hop_back_a_wave_is_itself_times_the_mirror_of_the_multiplier wx wy wz ψ hψ hx1 hy1 hz1 x
  obtain ⟨hx, hy, hz⟩ := hψ
  simp only [fieldStepG, oneOnEveryHop]
  rw [b1, b2, b3, hx x, hy x, hz x]
  ext <;> simp only [qmul] <;> ring

end APFPaper6.TurnRule3

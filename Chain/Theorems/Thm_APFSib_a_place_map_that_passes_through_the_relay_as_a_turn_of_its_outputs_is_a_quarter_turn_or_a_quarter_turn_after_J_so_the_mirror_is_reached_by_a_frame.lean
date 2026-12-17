/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_a_place_map_that_passes_through_the_relay_as_a_turn_of_its_outputs_is_a_quarter_turn_or_a_quarter_turn_after_J_so_the_mirror_is_reached_by_a_frame
title: A place map that passes through the relay as a turn of its outputs is a quarter turn or a quarter turn after
 J, so the mirror is reached by a frame
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 10:15 Pacific: "Yes", to "Shall I take on the first remaining reading?
 I'd ask which lossless whole-number maps turn the walk into a walk of the other hand, and test whether a frame is
 forced." Used: row 1645's two-part numbers of Gaussian integers, coins as matrices and the relay as a matrix
 (relayM), pass 763's weight, and row 1646's lemma that a Gaussian integer of weight one is a quarter turn.
status: RESEARCH, record 196. Not of record.
statement: in words. A place map is a two-by-two matrix W of Gaussian integers acting on a way's two parts. J takes
 (x, y) to (y, -x).
 1. W passes through the relay as a turn of the relay's two outputs (the relay after W is a turn of each output
    after the relay) exactly when W has the form [[a, b], [-b, a]]: it keeps the lines of the relay's two rows.
 2. Such a W whose first column has weight one is a quarter turn, or a quarter turn after J.
 3. A quarter turn u comes out of the relay as u on both outputs; a quarter turn u after J as -i u on the first
    and i u on the second.
 4. Both kinds lose nothing: columns of weight one, orthogonal.
 5. J twice is minus nothing done, and J goes with every quarter turn.
note: What it means. Sib 525 derived the count from a frame, a turn at each place. Here the frame is derived among
 all place-by-place whole-number maps that lose nothing. By hand: for a field of place maps to read the walk as the
 same walk at every place, each move, which reads its input through a row of the relay, must read it through the
 same row after the change; so each place map keeps the lines of the relay's rows and, by 1 and 2, is a quarter
 turn or a quarter turn after J. Each move puts out on one part, so whether J appears must be the same at every
 place. The field is then a frame, or a frame after one common J, which is a change of basis for the whole field
 (J is the second axis's map turned by minus i). By script (place_maps_that_make_the_other_hand.py, in this
 packet), of all 8^8 ways the place maps can act on the eight moves, 1,024 lose nothing and 32 come to rest; just
 four come from a field of place maps, and none exchanges a part: no turn, the half turn by the count, the count,
 and the count reversed (Sib 525). So among place maps, the mirror is reached by a frame, and by Sib 525 the frame
 is the count. WHAT IT DOES NOT SHOW. Maps that move places: a reflection of space also changes the hand, but it is
 not a step at a place. Maps between two places: the ruling of 19 November puts what is held between two places,
 and such holds are not covered here. That the step is a word of the world; anything about masses. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_ATwoPartNumbersWeightACoinActingOnItAWeightThatSeesOnlyTheWeightBeforeAndACoinThatKeepsTheRayOfEveryTwoPartNumber
import Mathlib.Tactic.FinCases
import Theorems.Thm_APFOne_the_relay_derived_every_coin_of_quarter_turns_that_doubles_weight_and_whose_round_brings_the_frame_back_is_a_frame_of_the_relay_or_its_mirror_and_two_rounds_are_the_knock

set_option autoImplicit false

open APFOne.Coins

namespace APFSib.PlaceMaps

/-- A Gaussian integer of weight nought is nought. -/
theorem a_gaussian_integer_of_weight_nought_is_nought (z : GI) (h : gnorm z = 0) : z = gzero := by
  obtain ⟨a, b⟩ := z
  unfold gnorm at h
  have ha : a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  have hb : b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  simp [gzero, ha, hb]

/-- 1. **A place map passes through the relay as a turn of its two outputs exactly when it has the form
[[a, b], [-b, a]].** The relay after W is (l on the first output, m on the second) after the relay, for some l and
m, exactly when W's last entry is its first and its third is minus its second. -/
theorem a_place_map_passes_through_the_relay_as_a_turn_of_its_outputs_iff_it_has_the_rotation_form (W : M2) :
    (∃ l m : GI, mmul relayM W = mmul ⟨l, gzero, gzero, m⟩ relayM) ↔
      (W.d = W.a ∧ W.c = gmul ⟨-1, 0⟩ W.b) := by
  obtain ⟨⟨ar, ai⟩, ⟨br, bi⟩, ⟨cr, ci⟩, ⟨dr, di⟩⟩ := W
  constructor
  · rintro ⟨⟨lr, li⟩, ⟨mr, mi⟩, h⟩
    simp only [mmul, relayM, gadd, gmul, gzero, M2.mk.injEq, GI.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩⟩ := h
    refine ⟨?_, ?_⟩ <;> simp only [gmul, GI.mk.injEq] <;> constructor <;> omega
  · rintro ⟨hd, hc⟩
    simp only [gmul, GI.mk.injEq] at hd hc
    obtain ⟨hd1, hd2⟩ := hd
    obtain ⟨hc1, hc2⟩ := hc
    refine ⟨⟨ar + bi, ai - br⟩, ⟨ar - bi, ai + br⟩, ?_⟩
    simp only [mmul, relayM, gadd, gmul, gzero, M2.mk.injEq, GI.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-- 2. **With its first column of weight one, such a map is a quarter turn or a quarter turn after J**, where J
takes (x, y) to (y, -x). -/
theorem a_place_map_of_the_rotation_form_with_a_column_of_weight_one_is_a_quarter_turn_or_one_after_J
    (W : M2) (hd : W.d = W.a) (hc : W.c = gmul ⟨-1, 0⟩ W.b) (hw : gnorm W.a + gnorm W.c = 1) :
    (∃ n : Fin 4, W = mscal (qturn n) mone) ∨
      (∃ n : Fin 4, W = mscal (qturn n) ⟨gzero, ⟨1, 0⟩, ⟨-1, 0⟩, gzero⟩) := by
  obtain ⟨a, b, c, d⟩ := W
  simp only at hd hc hw
  subst d
  subst c
  have hb : gnorm (gmul ⟨-1, 0⟩ b) = gnorm b := by
    obtain ⟨br, bi⟩ := b; simp only [gnorm, gmul]; ring
  rw [hb] at hw
  have h0a : 0 ≤ gnorm a := by obtain ⟨x, y⟩ := a; simp only [gnorm]; nlinarith [mul_self_nonneg x, mul_self_nonneg y]
  have h0b : 0 ≤ gnorm b := by obtain ⟨x, y⟩ := b; simp only [gnorm]; nlinarith [mul_self_nonneg x, mul_self_nonneg y]
  rcases (show gnorm a = 0 ∨ gnorm a = 1 by omega) with ha | ha
  · right
    have hb1 : gnorm b = 1 := by omega
    obtain ⟨n, hn⟩ := a_gaussian_integer_of_weight_one_is_a_quarter_turn b hb1
    refine ⟨n, ?_⟩
    rw [a_gaussian_integer_of_weight_nought_is_nought a ha, hn]
    fin_cases n <;> simp [mscal, qturn, gmul, gzero]
  · left
    have hb0 : gnorm b = 0 := by omega
    obtain ⟨n, hn⟩ := a_gaussian_integer_of_weight_one_is_a_quarter_turn a ha
    refine ⟨n, ?_⟩
    rw [a_gaussian_integer_of_weight_nought_is_nought b hb0, hn]
    fin_cases n <;> simp [mscal, mone, qturn, gmul, gzero]

/-- 3. **The two kinds pass through the relay.** A quarter turn u comes out as u on both outputs; a quarter turn u
after J comes out as -i u on the first output and i u on the second. -/
theorem a_quarter_turn_passes_through_the_relay_as_itself_on_both_outputs (n : Fin 4) :
    mmul relayM (mscal (qturn n) mone) = mmul ⟨qturn n, gzero, gzero, qturn n⟩ relayM := by
  fin_cases n <;> simp [mmul, relayM, mscal, mone, qturn, gadd, gmul, gzero]

theorem a_quarter_turn_after_J_passes_through_the_relay_as_minus_i_and_i_on_the_outputs (n : Fin 4) :
    mmul relayM (mscal (qturn n) ⟨gzero, ⟨1, 0⟩, ⟨-1, 0⟩, gzero⟩) =
      mmul ⟨gmul ⟨0, -1⟩ (qturn n), gzero, gzero, gmul ⟨0, 1⟩ (qturn n)⟩ relayM := by
  fin_cases n <;> simp [mmul, relayM, mscal, qturn, gadd, gmul, gzero]

/-- 4. Each kind keeps weight: its columns have weight one and are orthogonal. -/
theorem each_kind_has_columns_of_weight_one_and_orthogonal (n : Fin 4) :
    (gnorm (mscal (qturn n) mone).a + gnorm (mscal (qturn n) mone).c = 1 ∧
      gnorm (mscal (qturn n) mone).b + gnorm (mscal (qturn n) mone).d = 1 ∧ DoublesWeight (mscal (qturn n) mone)) ∧
    (gnorm (mscal (qturn n) ⟨gzero, ⟨1, 0⟩, ⟨-1, 0⟩, gzero⟩).a +
        gnorm (mscal (qturn n) ⟨gzero, ⟨1, 0⟩, ⟨-1, 0⟩, gzero⟩).c = 1 ∧
      gnorm (mscal (qturn n) ⟨gzero, ⟨1, 0⟩, ⟨-1, 0⟩, gzero⟩).b +
        gnorm (mscal (qturn n) ⟨gzero, ⟨1, 0⟩, ⟨-1, 0⟩, gzero⟩).d = 1 ∧
      DoublesWeight (mscal (qturn n) ⟨gzero, ⟨1, 0⟩, ⟨-1, 0⟩, gzero⟩)) := by
  fin_cases n <;> simp [mscal, mone, qturn, gmul, gnorm, gzero, DoublesWeight, gadd, gconj]

/-- 5. J twice is minus nothing done, and J goes with every quarter turn. -/
theorem J_twice_is_minus_nothing_done :
    mmul ⟨gzero, ⟨1, 0⟩, ⟨-1, 0⟩, gzero⟩ ⟨gzero, ⟨1, 0⟩, ⟨-1, 0⟩, gzero⟩ = mscal ⟨-1, 0⟩ mone := by
  simp [mmul, mscal, mone, gadd, gmul, gzero]

theorem J_goes_with_every_quarter_turn (n : Fin 4) :
    mmul ⟨gzero, ⟨1, 0⟩, ⟨-1, 0⟩, gzero⟩ (mscal (qturn n) mone) =
      mmul (mscal (qturn n) mone) ⟨gzero, ⟨1, 0⟩, ⟨-1, 0⟩, gzero⟩ := by
  fin_cases n <;> simp [mmul, mscal, mone, qturn, gadd, gmul, gzero]

end APFSib.PlaceMaps

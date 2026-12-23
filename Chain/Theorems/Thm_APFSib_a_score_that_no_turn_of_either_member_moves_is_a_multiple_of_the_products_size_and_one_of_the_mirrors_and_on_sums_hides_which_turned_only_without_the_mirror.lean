/-
name: APFSib_a_score_that_no_turn_of_either_member_moves_is_a_multiple_of_the_products_size_and_one_of_the_mirrors_and_on_sums_hides_which_turned_only_without_the_mirror
title: A score that no turn of either member moves is a multiple of the product's size and one of the mirror's, and on sums hides which turned only without the mirror
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. With both members raw, which one turned is still there in the block.
 2. A score moved by neither member's turn is m times the product's size plus n times the mirror's.
 3. On sums, which member turned in one term is hidden exactly when n is nought.
 4. The mirror's size is blind to each member's own turn and still tells which one turned.
note: So superposition, read as blindness, brings P10's turn down to one yes or no and does not settle it. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ABlockOfTwoMembersOverTheRealsAndAScoreThatNoTurnOfEitherMemberMoves

set_option autoImplicit false

namespace APFSib.BlindJoint

theorem turn1_raw (p q r s : ℝ) : turn1 (raw p q r s) = raw (-q) p r s := by ext <;> simp [turn1, raw]

theorem turn2_raw (p q r s : ℝ) : turn2 (raw p q r s) = raw p q (-s) r := by ext <;> simp [turn2, raw]

/-- **1.** Both members raw and live: which one turned is still there in the block. -/
theorem being_raw_does_not_hide_it (p q r s : ℝ) (hz : p ≠ 0 ∨ q ≠ 0) (hw : r ≠ 0 ∨ s ≠ 0) :
    turn1 (raw p q r s) ≠ turn2 (raw p q r s) := by
  intro h
  have h1 : -(q * r) = -(p * s) := congrArg Block.a h
  have h2 : -(q * s) = p * r := congrArg Block.b h
  have e : (p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) = 0 := by 
    linear_combination (-(p * r + q * s)) * h2 + (-(q * r - p * s)) * h1
  rcases mul_eq_zero.1 e with e | e
  · rcases hz with h | h <;> [have := pow_pos (abs_pos.2 h) 2; have := pow_pos (abs_pos.2 h) 2] <;>
      rw [sq_abs] at this <;> nlinarith [sq_nonneg p, sq_nonneg q]
  · rcases hw with h | h <;> [have := pow_pos (abs_pos.2 h) 2; have := pow_pos (abs_pos.2 h) 2] <;>
      rw [sq_abs] at this <;> nlinarith [sq_nonneg r, sq_nonneg s]

theorem sizes_are_blind (x : Block) :
    prodSize (turn1 x) = prodSize x ∧ prodSize (turn2 x) = prodSize x ∧
    conjSize (turn1 x) = conjSize x ∧ conjSize (turn2 x) = conjSize x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [prodSize, conjSize, turn1, turn2] <;> ring

/-- **2.** The blind scores: a multiple of the product's size and a multiple of the conjugate's. -/
theorem blind_scores_split (S : Score) :
    Blind S ↔ ∃ m n : ℝ, ∀ x, S.of x = m * prodSize x + n * conjSize x := by
  constructor
  · rintro ⟨h1, h2⟩
    have e : ∀ x, S.of (turn1 x) = S.of x := h1
    have f : ∀ x, S.of (turn2 x) = S.of x := h2
    have a1 := e ⟨1, 0, 0, 0⟩; have a2 := e ⟨0, 1, 0, 0⟩
    have a3 := e ⟨1, 1, 0, 0⟩; have a4 := e ⟨1, 0, 1, 0⟩
    have a5 := e ⟨1, 0, 0, 1⟩; have a6 := e ⟨0, 1, 0, 1⟩
    have b1 := f ⟨1, 0, 0, 0⟩; have b2 := f ⟨0, 0, 1, 0⟩
    have b3 := f ⟨1, 1, 0, 0⟩; have b4 := f ⟨0, 0, 1, 1⟩
    have b5 := f ⟨1, 0, 1, 0⟩
    simp only [Score.of, turn1, turn2] at a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5
    norm_num at a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5
    have hbb : S.bb = S.aa := by linarith
    have hcc : S.cc = S.aa := by linarith
    have hdd : S.dd = S.aa := by linarith
    have hab : S.ab = 0 := by linarith
    have hcd : S.cd = 0 := by linarith
    have hac : S.ac = 0 := by linarith
    have hbd : S.bd = 0 := by linarith
    have hbc : S.bc = -S.ad := by linarith
    refine ⟨S.aa / 2 - S.ad / 4, S.aa / 2 + S.ad / 4, fun x => ?_⟩
    simp only [Score.of, prodSize, conjSize, hbb, hcc, hdd, hab, hcd, hac, hbd, hbc]; ring
  · rintro ⟨m, n, h⟩
    refine ⟨fun x => ?_, fun x => ?_⟩ <;> obtain ⟨p1, p2, c1, c2⟩ := sizes_are_blind x <;>
      simp only [h, p1, p2, c1, c2]

/-- **3.** Turning either member of a whole joint moves no blind score. -/
theorem a_blind_score_sees_no_turn (S : Score) (h : Blind S) (x : Block) :
    S.of (turn1 x) = S.of x ∧ S.of (turn2 x) = S.of x := ⟨h.1 x, h.2 x⟩

/-- **4.** On sums: which member turned in one term is hidden exactly when the score has no mirror half. -/
theorem which_turned_is_hidden_iff_no_mirror (S : Score) (m n : ℝ)
    (h : ∀ x, S.of x = m * prodSize x + n * conjSize x) :
    (∀ x y, S.of (plus x (turn1 y)) = S.of (plus x (turn2 y))) ↔ n = 0 := by
  constructor
  · intro e
    have := e ⟨0, 0, 1, 0⟩ (raw 1 0 1 0)
    rw [h, h] at this
    simp only [prodSize, conjSize, plus, turn1, turn2, raw] at this
    norm_num at this
    linarith
  · rintro rfl x y
    rw [h, h]
    simp only [prodSize, plus, turn1, turn2]; ring

/-- **5.** The conjugate's size is blind to each member's own turn, and still tells which one turned. -/
theorem the_mirror_half_tells :
    ∃ S : Score, Blind S ∧ ∃ x y, S.of (plus x (turn1 y)) ≠ S.of (plus x (turn2 y)) := by
  refine ⟨⟨1, 1, 1, 1, 0, 0, 2, -2, 0, 0⟩, (blind_scores_split _).2 ⟨0, 1, fun x => ?_⟩,
    ⟨0, 0, 1, 0⟩, raw 1 0 1 0, ?_⟩
  · simp only [Score.of, prodSize, conjSize]; ring
  · simp only [Score.of, plus, turn1, turn2, raw]; norm_num

end APFSib.BlindJoint

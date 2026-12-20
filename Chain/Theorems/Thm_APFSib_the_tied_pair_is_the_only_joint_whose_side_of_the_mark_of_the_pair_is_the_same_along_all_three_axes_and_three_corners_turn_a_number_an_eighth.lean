/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_the_tied_pair_is_the_only_joint_whose_side_of_the_mark_of_the_pair_is_the_same_along_all_three_axes_and_three_corners_turn_a_number_an_eighth
title: The tied pair is the only joint whose side of the mark of the pair is the same along all three axes, and that
 side is opposed. Three corners turn a number an eighth, times 2 + 2i
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 12:01: "lets take this further before we reach out... keep pushing here". The
 question carried over: the occupant as the pair tied on the side opposed is SUPPLIED (26 November), and no ruling
 picks the side opposed over the side alike (Sib 573).
status: theorems on supplied definitions: the one world's relay (APFPaper6.MarkWorld.relay), the pair map pairOf, the
 tied pair TwoWays.singlet, jcmul, jadd, the mark of the pair's sides (TwoWaysGrid.gainPair: true the side alike,
 false the side opposed), zeroJ, and this packet's nextJ. "Wholly on a side" is the other side's gain being nought.
 Research under record 196; no count change.
statement: in words.
 1. nextJ is the common corner: on a pair it is the pair of the two ways' numbers relayed, and it adds.
 2. A joint wholly on the side opposed along the reading axis and along the next axis is a multiple of the tied pair,
    and every multiple of the tied pair is.
 3. The common corner turns the tied pair by -2i, so the tied pair is wholly opposed along all three axes.
 4. The crossed control, the source's side opposed when the factors do not match, is wholly opposed along the reading
    axis and wholly alike along the next.
 5. No joint but nought is wholly alike along all three axes.
 6. So a joint, not nought, whose side is the same along all three axes is a multiple of the tied pair, and its side
    is opposed.
 7. Three corners bring a way's number back, times 2 + 2i: an eighth turn, with weight multiplied by eight.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. That the occupant's tie must be the same
 along every axis is not on file; these theorems say what it would give.
-/
import Definitions.Def_APFSib_TheJointLaidAlongTheNextAxisBothWaysRelayedTheCommonCorner

set_option autoImplicit false

namespace APFSib.TheTieAlongTheAxes

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid

/-- 1a. On a pair, the common corner is the pair of the two ways' numbers relayed. -/
theorem the_common_corner_on_a_pair_is_the_pair_of_the_relayed_numbers (a b : Num4) :
    nextJ (pairOf a b) = pairOf (APFPaper6.MarkWorld.relay a) (APFPaper6.MarkWorld.relay b) := by
  simp only [nextJ, pairOf, cmul, APFPaper6.MarkWorld.relay]
  refine Prod.ext ?_ ?_ <;> ext <;> dsimp only <;> ring

/-- 1b. The common corner adds: it is the common corner on sums of pairs too. -/
theorem the_common_corner_adds (J K : Joint2) :
    nextJ (jadd J K) = jadd (nextJ J) (nextJ K) := by
  simp only [nextJ, jadd, nadd, APFPaper6.MarkWorld.relay]
  refine Prod.ext ?_ ?_ <;> ext <;> dsimp only <;> ring

/-- 2. Wholly on the side opposed along the reading axis and the next is exactly a multiple of the tied pair. -/
theorem wholly_opposed_along_two_axes_iff_a_multiple_of_the_tied_pair (J : Joint2) :
    (gainPair true J = zeroJ ∧ gainPair true (nextJ J) = zeroJ) ↔
      ∃ c1 c2 : ℤ, J = jcmul c1 c2 singlet := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  constructor
  · rintro ⟨h1, h2⟩
    simp only [gainPair, zeroJ, nextJ, APFPaper6.MarkWorld.relay, Prod.mk.injEq, Num4.mk.injEq] at h1 h2
    obtain ⟨⟨ha, hb, -, -⟩, ⟨-, -, hg, hh⟩⟩ := h1
    obtain ⟨⟨h2a, h2b, -, -⟩, ⟨-, -, h2c, h2d⟩⟩ := h2
    subst ha hb hg hh
    refine ⟨c, d, ?_⟩
    simp only [jcmul, singlet, cmul, Prod.mk.injEq, Num4.mk.injEq]
    refine ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by linarith, by linarith, by ring, by ring⟩⟩
  · rintro ⟨c1, c2, hJ⟩
    simp only [jcmul, singlet, cmul, Prod.mk.injEq, Num4.mk.injEq] at hJ
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨he, hf, hg, hh⟩⟩ := hJ
    subst ha hb hc hd he hf hg hh
    simp only [gainPair, zeroJ, nextJ, APFPaper6.MarkWorld.relay, Prod.mk.injEq, Num4.mk.injEq]
    refine ⟨⟨⟨by ring, by ring, trivial, trivial⟩, ⟨trivial, trivial, by ring, by ring⟩⟩,
      ⟨⟨by ring, by ring, trivial, trivial⟩, ⟨trivial, trivial, by ring, by ring⟩⟩⟩

/-- 3. The common corner turns the tied pair by -2i; the tied pair is wholly opposed along all three axes. -/
theorem the_common_corner_turns_the_tied_pair_by_minus_two_i_and_it_is_opposed_along_all_three_axes :
    nextJ singlet = jcmul 0 (-2) singlet ∧
    gainPair true singlet = zeroJ ∧ gainPair true (nextJ singlet) = zeroJ ∧
    gainPair true (nextJ (nextJ singlet)) = zeroJ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [nextJ, jcmul, singlet, cmul, gainPair, zeroJ, APFPaper6.MarkWorld.relay]

/-- 4. The crossed control: wholly opposed along the reading axis, wholly alike along the next. -/
theorem the_crossed_control_is_opposed_along_the_reading_axis_and_alike_along_the_next :
    gainPair true ((⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩) : Joint2) = zeroJ ∧
    gainPair false (nextJ ((⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩) : Joint2)) = zeroJ ∧
    nextJ ((⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩) : Joint2) ≠ zeroJ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [gainPair, zeroJ]
  · simp [gainPair, zeroJ, nextJ, APFPaper6.MarkWorld.relay]
  · simp [zeroJ, nextJ, APFPaper6.MarkWorld.relay]

/-- 5. No joint but nought is wholly alike along all three axes. -/
theorem no_joint_but_nought_is_wholly_alike_along_all_three_axes (J : Joint2)
    (h1 : gainPair false J = zeroJ) (h2 : gainPair false (nextJ J) = zeroJ)
    (h3 : gainPair false (nextJ (nextJ J)) = zeroJ) : J = zeroJ := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  simp only [gainPair, zeroJ, nextJ, APFPaper6.MarkWorld.relay, Prod.mk.injEq, Num4.mk.injEq] at h1 h2 h3
  obtain ⟨⟨-, -, hc, hd⟩, ⟨he, hf, -, -⟩⟩ := h1
  subst hc hd he hf
  obtain ⟨⟨-, -, h2a, h2b⟩, ⟨h2c, h2d, -, -⟩⟩ := h2
  obtain ⟨⟨-, -, h3a, h3b⟩, ⟨h3c, h3d, -, -⟩⟩ := h3
  have hg : g = -a := by linarith
  have hh : h = -b := by linarith
  subst hg hh
  have ha : a = 0 := by linarith
  have hb : b = 0 := by linarith
  subst ha hb
  rfl

/-- 6. A joint, not nought, whose side is the same along all three axes is a multiple of the tied pair, on the side
opposed. -/
theorem a_joint_whose_side_is_the_same_along_all_three_axes_is_the_tied_pair_on_the_side_opposed (J : Joint2)
    (hJ : J ≠ zeroJ)
    (hsame : (gainPair true J = zeroJ ∧ gainPair true (nextJ J) = zeroJ ∧
        gainPair true (nextJ (nextJ J)) = zeroJ) ∨
      (gainPair false J = zeroJ ∧ gainPair false (nextJ J) = zeroJ ∧
        gainPair false (nextJ (nextJ J)) = zeroJ)) :
    (∃ c1 c2 : ℤ, J = jcmul c1 c2 singlet) ∧
      gainPair true J = zeroJ ∧ gainPair true (nextJ J) = zeroJ ∧
      gainPair true (nextJ (nextJ J)) = zeroJ := by
  rcases hsame with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨(wholly_opposed_along_two_axes_iff_a_multiple_of_the_tied_pair J).1 ⟨h1, h2⟩, h1, h2, h3⟩
  · exact absurd (no_joint_but_nought_is_wholly_alike_along_all_three_axes J h1 h2 h3) hJ

/-- 7. Three corners bring a way's number back, times 2 + 2i. -/
theorem three_corners_bring_a_number_back_times_two_plus_two_i (q : Num4) :
    APFPaper6.MarkWorld.relay (APFPaper6.MarkWorld.relay (APFPaper6.MarkWorld.relay q)) = cmul 2 2 q := by
  simp only [APFPaper6.MarkWorld.relay, cmul]
  ext <;> dsimp only <;> ring

end APFSib.TheTieAlongTheAxes

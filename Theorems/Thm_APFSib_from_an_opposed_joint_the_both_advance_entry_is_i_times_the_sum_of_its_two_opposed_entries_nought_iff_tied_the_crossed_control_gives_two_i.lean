/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_from_an_opposed_joint_the_both_advance_entry_is_i_times_the_sum_of_its_two_opposed_entries_nought_iff_tied_the_crossed_control_gives_two_i
title: From an opposed joint, the both-advance entry of the common corner is i times the sum of its two opposed
 entries: nought iff the joint is tied. The crossed control gives 2i
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 03:13: "Yes", to Sib's question "Shall I test those three against the 'both
 advance' entry?". Auditor 212 (Checks212.outgoing): on the actual two ticks with any link tables the same entry,
 up to a turn by the links, vanishes iff the incoming opposed joint is tied. This file types the common corner's
 entry; the links only turn it (Auditor 212).
status: theorems on supplied definitions: the mark of the pair's sides, the tied pair and jcmul (APFPaper6), Sib's
 nextJ (Closet f8b239d, copied byte for byte) and this packet's bothAdvance and crossedControl. Research under
 record 196; no count change.
statement: in words. A joint's two opposed entries are a = J.1's last two parts (first way with the axis, second
 against) and b = J.2's first two (first against, second with), each read as a + i b of its two integers.
 1. From a joint wholly opposed along the reading axis, the both-advance entry of the common corner is i (a + b).
 2. It is nought iff the joint is a multiple of the tied pair.
 3. The tied pair's two opposed entries are reverses (b = -a); the crossed control's are alike (b = a).
 4. The tied pair's both-advance entry is nought.
 5. The crossed control is wholly opposed along the reading axis, and its both-advance entry is 2i.
note: The test of the three installed sentences is in the packet README. The entry is the sum of two arrivals at one
 corner. Oriented multiplicity is the arithmetic of that sum: it makes the arrivals cancel when they are reverses,
 and add when they are alike. It does not say which they are. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSib_TheBothAdvanceEntryOfTheCommonCornerAndTheCrossedControl

set_option autoImplicit false

namespace APFSib.TheBothAdvanceEntry

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.TheTieAlongTheAxes

/-- 1. From an opposed joint, the both-advance entry is i times the sum of the two opposed entries. -/
theorem from_an_opposed_joint_the_both_advance_entry_is_i_times_the_sum_of_its_two_opposed_entries
    (J : Joint2) (ho : gainPair true J = zeroJ) :
    bothAdvance J = (-(J.1.z + J.2.x), J.1.y + J.2.r) := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  simp [gainPair, zeroJ] at ho
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := ho
  simp [bothAdvance, nextJ, APFPaper6.MarkWorld.relay]
  ring

/-- 2. From an opposed joint, the both-advance entry is nought iff the joint is a multiple of the tied pair. -/
theorem from_an_opposed_joint_the_both_advance_entry_is_nought_iff_the_joint_is_tied
    (J : Joint2) (ho : gainPair true J = zeroJ) :
    bothAdvance J = (0, 0) ↔ ∃ c1 c2 : ℤ, J = jcmul c1 c2 singlet := by
  rw [from_an_opposed_joint_the_both_advance_entry_is_i_times_the_sum_of_its_two_opposed_entries J ho]
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  simp [gainPair, zeroJ] at ho
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := ho
  constructor
  · intro hz
    simp only [Prod.mk.injEq] at hz
    refine ⟨c, d, ?_⟩
    simp [jcmul, cmul, singlet]
    omega
  · rintro ⟨c1, c2, hc⟩
    simp [jcmul, cmul, singlet] at hc
    simp only [Prod.mk.injEq]
    omega

/-- 3. The tied pair's two opposed entries are reverses; the crossed control's are alike. -/
theorem the_tied_pairs_opposed_entries_are_reverses_the_crossed_controls_are_alike :
    (singlet.1.y = -singlet.2.r ∧ singlet.1.z = -singlet.2.x) ∧
      (crossedControl.1.y = crossedControl.2.r ∧ crossedControl.1.z = crossedControl.2.x) := by
  simp [singlet, crossedControl]

/-- 4. The tied pair's both-advance entry is nought. -/
theorem the_tied_pairs_both_advance_entry_is_nought : bothAdvance singlet = (0, 0) := by
  simp [bothAdvance, nextJ, singlet, APFPaper6.MarkWorld.relay]

/-- 5. The crossed control is opposed along the reading axis, and its both-advance entry is 2i. -/
theorem the_crossed_control_is_opposed_and_its_both_advance_entry_is_two_i :
    gainPair true crossedControl = zeroJ ∧ bothAdvance crossedControl = (0, 2) := by
  refine ⟨?_, ?_⟩
  · simp [gainPair, zeroJ, crossedControl]
  · simp [bothAdvance, nextJ, crossedControl, APFPaper6.MarkWorld.relay]

end APFSib.TheBothAdvanceEntry

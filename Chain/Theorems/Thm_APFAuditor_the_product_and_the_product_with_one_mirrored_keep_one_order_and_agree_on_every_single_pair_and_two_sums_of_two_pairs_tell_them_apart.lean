/-
name: APFAuditor_the_product_and_the_product_with_one_mirrored_keep_one_order_and_agree_on_every_single_pair_and_two_sums_of_two_pairs_tell_them_apart
title: The product and the product with one mirrored keep one order and agree on every single pair, and two sums of two pairs tell them apart
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 247, 21 December 2026, Closet auditor/247, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. oneOrder, sameAnchor: both take the inputs in one order with one knock, and start alike. The one turns by i with each; the other turns by i with the first and back with the second.
 2. oneTerm, twoTerms: on one pair their sizes agree; on two sums of two pairs they are four and four, and four and nought.
 3. exactGap, oneComparison: for a score that no turn of either member moves, one comparison settles that no mirrored part is in it.
note: So one order of reading leaves both senses open. That the two sums read alike is a premise. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TheProductAndTheMirroredProductOnOneBlockWithOneOrder
import Theorems.Thm_APFSib_a_score_that_no_turn_of_either_member_moves_is_a_multiple_of_the_products_size_and_one_of_the_mirrors_and_on_sums_hides_which_turned_only_without_the_mirror
import Definitions.Def_APFSib_ABlockOfTwoMembersOverTheRealsAndAScoreThatNoTurnOfEitherMemberMoves

set_option autoImplicit false

namespace Auditor247

open APFSib.BlindJoint

theorem oneOrder (p q r s : ℝ) :
    turn1 (raw p q r s) = raw (J (p,q)).1 (J (p,q)).2 r s ∧
    turn2 (raw p q r s) = raw p q (J (r,s)).1 (J (r,s)).2 :=
  ⟨turn1_raw p q r s, turn2_raw p q r s⟩

theorem sameAnchor (z : Block) :
    direct base = (1,0) ∧ mirror base = (1,0) ∧
    direct (turn1 z) = J (direct z) ∧ direct (turn2 z) = J (direct z) ∧
    mirror (turn1 z) = J (mirror z) ∧ mirror (turn2 z) = -J (mirror z) := by
  simp [direct,mirror,J,base,raw,turn1,turn2,Prod.ext_iff]
  ring_nf
  simp

theorem oneTerm (p q r s : ℝ) :
    prodSize (raw p q r s) = conjSize (raw p q r s) := by
  unfold prodSize conjSize raw
  dsimp
  ring

theorem twoTerms : prodSize left = 4 ∧ prodSize right = 4 ∧
    conjSize left = 4 ∧ conjSize right = 0 := by
  norm_num [left,right,base,raw,turn1,turn2,plus,prodSize,conjSize]

theorem exactGap (S : Score) (m n : ℝ)
    (h : ∀ x, S.of x = m * prodSize x + n * conjSize x) :
    S.of left - S.of right = 4 * n := by
  obtain ⟨a,b,c,d⟩ := twoTerms
  rw [h,h,a,b,c,d]
  ring

/-- One equality per score suffices in the stated domain. -/
theorem oneComparison (S : Score) (blind : Blind S) :
    (S.of left = S.of right) ↔
    ∀ x y, S.of (plus x (turn1 y)) = S.of (plus x (turn2 y)) := by
  obtain ⟨m,n,h⟩ := (blind_scores_split S).mp blind
  constructor
  · intro e
    apply (which_turned_is_hidden_iff_no_mirror S m n h).mpr
    linarith [exactGap S m n h]
  · intro e
    exact e (turn1 base) base

end Auditor247

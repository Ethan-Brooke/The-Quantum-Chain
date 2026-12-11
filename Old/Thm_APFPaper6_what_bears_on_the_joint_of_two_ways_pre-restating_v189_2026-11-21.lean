/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_what_bears_on_the_joint_of_two_ways
title: What bears on the choice of a joint for two ways at a place: pairs are not closed under adding; a multiple of either way's number is that multiple of the pair, so a quarter turn of one and a quarter turn back of the other leave the pair; a multiple of the joint is the same held state; and with the second way read in the mirror a common quarter turn leaves the pair
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's word of 2026-11-20 00:32 HST: "Tee up joint". The pull-back seat's
 record of the ruling of 2026-11-19 06:53 HST, read in full: it does not settle "Two objects". Paper 5
 Technical Supplement v7.33, lines 2064 to 2150 and 2213 to 2240 (Q4B, Q4C, Q4D: orientation-preserving
 embeddings, the debt-free split composite, the balancing lemma, parameter counting). This seat's K4
 files of 2026-11-13: the headers of Def_APFPaper5_K4_TwoSheets, Thm_APFPaper5_K4_two_sheets and
 Thm_APFPaper5_K4_mirror_sheet. This seat's passes 87 and 88 for two ways.
status: PROVED of the SUPPLIED joint of pass 87, which is NOT RULED. Written for the tee-up of
 2026-11-20 on what two things at a place hold. No declared input is consumed.
consumes_inputs: none.
statement:
 - (pairs_are_not_closed_under_adding) two pairs whose sum is no pair.
 - (a_multiple_of_either_ways_number_is_that_multiple_of_the_pair,
   a_quarter_turn_of_one_way_and_a_quarter_turn_back_of_the_other_leave_the_pair,
   a_quarter_turn_of_each_way_is_the_reverse_of_the_pair) on the joint of pass 87 the two ways share
   one quarter turn.
 - (with_the_second_way_read_in_the_mirror_a_common_quarter_turn_leaves_the_pair) the pair of a number
   with a mirror image is left as it was by a quarter turn of both.
 - (what_a_way_can_gain_on_a_multiple_of_the_joint, a_gain_on_a_multiple_of_the_joint,
   a_turn_on_a_multiple_of_the_joint, a_fragment_on_a_multiple_of_the_joint,
   a_word_runs_from_a_multiple_of_the_joint_iff, a_multiple_of_the_joint_is_the_same_held_state,
   the_common_quarter_turn_of_the_joint_is_the_same_held_state) a joint and any multiple of it that is
   not nought have the same continuation class in every context, so a common turn changes nothing
   that can follow.
not claimed: that two things at a place hold this joint; anything about a joint with no shared quarter
 turn (the two sheets of 2026-11-13), which is not built in the grid world; how often. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Theorems.Thm_APFPaper6_two_ways_at_a_place_as_a_world_with_records
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TwoWays

/-- Pairs are not closed under adding: two pairs whose sum is no pair. -/
theorem pairs_are_not_closed_under_adding :
    ∃ a b c d : Num4, ¬ ∃ e f : Num4, jadd (pairOf a b) (pairOf c d) = pairOf e f := by
  refine ⟨⟨1, 0, 0, 0⟩, singlet.1, ⟨0, 0, 1, 0⟩, singlet.2, ?_⟩
  rintro ⟨e, f, h⟩
  have h' : singlet = pairOf e f := (every_joint_is_a_sum_of_two_pairs singlet).trans h
  exact an_antisymmetric_joint_is_not_a_pair singlet the_antisymmetric_joint_is_antisymmetric
    ⟨e, f, h'⟩

/-- A multiple of either way's number is that multiple of the pair. -/
theorem a_multiple_of_either_ways_number_is_that_multiple_of_the_pair (c1 c2 : ℤ) (a b : Num4) :
    pairOf (cmul c1 c2 a) b = jcmul c1 c2 (pairOf a b) ∧
      pairOf a (cmul c1 c2 b) = jcmul c1 c2 (pairOf a b) := by
  constructor <;> refine Prod.ext ?_ ?_ <;> ext <;> simp only [pairOf, cmul, jcmul] <;> ring

/-- A quarter turn of one way and a quarter turn back of the other leave the pair as it was: which of
the two was turned is not held. -/
theorem a_quarter_turn_of_one_way_and_a_quarter_turn_back_of_the_other_leave_the_pair
    (a b : Num4) : pairOf (quarter a) (quarter (quarter (quarter b))) = pairOf a b := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [pairOf, cmul, quarter] <;> ring

/-- A quarter turn of each way is the reverse of the pair. -/
theorem a_quarter_turn_of_each_way_is_the_reverse_of_the_pair (a b : Num4) :
    pairOf (quarter a) (quarter b) = jcmul (-1) 0 (pairOf a b) := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [pairOf, cmul, quarter, jcmul] <;> ring

/-- With the second way's number read in the mirror, a quarter turn of both leaves the pair as it
was. -/
theorem with_the_second_way_read_in_the_mirror_a_common_quarter_turn_leaves_the_pair
    (a b : Num4) :
    pairOf (quarter a) (MarkWorld.flipNum (quarter b)) = pairOf a (MarkWorld.flipNum b) := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [pairOf, cmul, quarter, MarkWorld.flipNum] <;> ring

/-! ### A multiple of the joint is the same held state -/

theorem what_a_way_can_gain_on_a_multiple_of_the_joint (c1 c2 : ℤ) (hc : c1 ≠ 0 ∨ c2 ≠ 0)
    (w s : Bool) (J : Joint2) : sideOpen w s (jcmul c1 c2 J) ↔ sideOpen w s J := by
  cases w
  · show MarkWorld.SideOpen s (cmul c1 c2 J.1) ∨ MarkWorld.SideOpen s (cmul c1 c2 J.2) ↔
      MarkWorld.SideOpen s J.1 ∨ MarkWorld.SideOpen s J.2
    rw [a_side_of_a_multiple_is_open_iff, a_side_of_a_multiple_is_open_iff]
    tauto
  · cases s
    · exact (a_multiple_is_held_iff c1 c2 J.2).trans ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
    · exact (a_multiple_is_held_iff c1 c2 J.1).trans ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩

theorem a_gain_on_a_multiple_of_the_joint (c1 c2 : ℤ) (w s : Bool) (J : Joint2) :
    gained w s (jcmul c1 c2 J) = jcmul c1 c2 (gained w s J) := by
  cases w <;> cases s <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [gained, gainFirst, gainSecond, jcmul, cmul, MarkWorld.partOn] <;> ring

theorem a_turn_on_a_multiple_of_the_joint (c1 c2 : ℤ) (J : Joint2) :
    turnFirst (jcmul c1 c2 J) = jcmul c1 c2 (turnFirst J) ∧
      turnSecond (jcmul c1 c2 J) = jcmul c1 c2 (turnSecond J) := by
  constructor <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [turnFirst, turnSecond, actFirst, jcmul, cmul, nadd, MarkWorld.relay] <;> ring

/-- A fragment runs from a multiple of the joint exactly when it runs from the joint, and leaves that
multiple of what it would have left. -/
theorem a_fragment_on_a_multiple_of_the_joint (c1 c2 : ℤ) (hc : c1 ≠ 0 ∨ c2 ≠ 0) {g h : Ctx}
    (f : Fr g h) (x : St) :
    (runs f (x.1, jcmul c1 c2 x.2) ↔ runs f x) ∧
      act f (x.1, jcmul c1 c2 x.2) = ((act f x).1, jcmul c1 c2 (act f x).2) := by
  cases f with
  | rd w s => exact ⟨Iff.rfl, rfl⟩
  | mk w s =>
      refine ⟨what_a_way_can_gain_on_a_multiple_of_the_joint c1 c2 hc w s x.2, ?_⟩
      show ((Function.update x.1 (recOf w _ s) true, gained w s (jcmul c1 c2 x.2)) : St) =
        (Function.update x.1 (recOf w _ s) true, jcmul c1 c2 (gained w s x.2))
      rw [a_gain_on_a_multiple_of_the_joint]
  | turn1 =>
      refine ⟨Iff.rfl, ?_⟩
      show ((x.1, turnFirst (jcmul c1 c2 x.2)) : St) = (x.1, jcmul c1 c2 (turnFirst x.2))
      rw [(a_turn_on_a_multiple_of_the_joint c1 c2 x.2).1]
  | turn2 =>
      refine ⟨Iff.rfl, ?_⟩
      show ((x.1, turnSecond (jcmul c1 c2 x.2)) : St) = (x.1, jcmul c1 c2 (turnSecond x.2))
      rw [(a_turn_on_a_multiple_of_the_joint c1 c2 x.2).2]

/-- A word runs from a multiple of the joint exactly when it runs from the joint. -/
theorem a_word_runs_from_a_multiple_of_the_joint_iff (c1 c2 : ℤ) (hc : c1 ≠ 0 ∨ c2 ≠ 0) :
    {g h : Ctx} → (W : Word Fr g h) → ∀ x : St,
      (∃ y : St, Executes step W (x.1, jcmul c1 c2 x.2) y) ↔ ∃ y : St, Executes step W x y
  | _, _, Word.nil _, x => ⟨fun _ => ⟨x, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  | _, _, @Word.cons _ _ _ _ _ f w, x => by
      obtain ⟨hr, ha⟩ := a_fragment_on_a_multiple_of_the_joint c1 c2 hc f x
      have ih := a_word_runs_from_a_multiple_of_the_joint_iff c1 c2 hc w (act f x)
      constructor
      · rintro ⟨y, y1, ⟨hrun, hy1⟩, hrest⟩
        rw [hy1, ha] at hrest
        obtain ⟨z, hz⟩ := ih.mp ⟨y, hrest⟩
        exact ⟨z, act f x, ⟨hr.mp hrun, rfl⟩, hz⟩
      · rintro ⟨y, y1, ⟨hrun, hy1⟩, hrest⟩
        rw [hy1] at hrest
        obtain ⟨z, hz⟩ := ih.mpr ⟨y, hrest⟩
        refine ⟨z, act f (x.1, jcmul c1 c2 x.2), ⟨hr.mpr hrun, rfl⟩, ?_⟩
        rw [ha]
        exact hz

/-- A joint and any multiple of it that is not nought have the same continuation class, in every
context: a common multiple changes nothing that can follow. -/
theorem a_multiple_of_the_joint_is_the_same_held_state (c1 c2 : ℤ) (hc : c1 ≠ 0 ∨ c2 ≠ 0)
    (g : Ctx) (x : St) (w : WordFrom Fr g) :
    InClass g (x.1, jcmul c1 c2 x.2) w ↔ InClass g x w := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(a_word_runs_from_a_multiple_of_the_joint_iff c1 c2 hc w.2 x).mp h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(a_word_runs_from_a_multiple_of_the_joint_iff c1 c2 hc w.2 x).mpr h1, h2⟩

/-- The common quarter turn of the joint changes nothing that can follow. -/
theorem the_common_quarter_turn_of_the_joint_is_the_same_held_state (g : Ctx) (x : St)
    (w : WordFrom Fr g) : InClass g (x.1, jquarter x.2) w ↔ InClass g x w := by
  have e : jquarter x.2 = jcmul 0 1 x.2 := by
    refine Prod.ext ?_ ?_ <;> ext <;> simp only [jquarter, quarter, jcmul, cmul] <;> ring
  rw [e]
  exact a_multiple_of_the_joint_is_the_same_held_state 0 1 (Or.inr one_ne_zero) g x w

end APFPaper6.TwoWays

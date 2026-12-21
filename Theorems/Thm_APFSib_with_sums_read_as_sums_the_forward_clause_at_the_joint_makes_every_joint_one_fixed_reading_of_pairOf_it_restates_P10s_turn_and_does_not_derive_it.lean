/-
APF Foundation Ledger — research row (carried by the builder, 2026-12-21; not gated, not an installed count change)
name: APFSib_with_sums_read_as_sums_the_forward_clause_at_the_joint_makes_every_joint_one_fixed_reading_of_pairOf_it_restates_P10s_turn_and_does_not_derive_it
title: With sums read as sums, the forward clause at the joint makes every joint one fixed reading of pairOf
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet d295cad, 17cd862 and the check of 13:45, 21 December 2026; carried on her yes of MSG 646 §5 and
 the author's "Yes - proceed as advised" of 15:00. The bound name that the gate reserves is renamed V. Definitions and
 theorems stand in separate files; no statement is changed.
status: PROVED (standard axioms).
statement: in words. A joint of two ways takes two ways, each two Gaussian numbers, to four Gaussian entries.
 1. If the joint reads sums of either way as sums, and either way's quarter turn turns the joint forward, the joint is
    one fixed reading of the pair, entry by entry, through its values on the unit ways.
 2. Which way was turned is then not told, and pairs that agree as pairs are read alike.
 3. The master's pairOf is the pair of the two ways' Gaussian parts, and its common turn is the knock.
 4. Controls: the mirror reads sums and meets the first half of the forward clause and not the second; the joint that
    reads every pair as nought meets both conditions.
note: With sums read as sums, the forward clause holds exactly when the joint is a Gaussian-linear reading of the
 pair. This restates P10's turn and does not derive it. The count on this route is 14, or 13 if all of P10 were
 derived (Auditor 246). P10 stays counted, once, at pairOf.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AJointOfTwoWaysThatTurnsForwardWithEitherWayAndReadsSumsItsRawJointAndASmallerCarrier
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFSib.FrameP10

open scoped BigOperators

section Scalars

variable (f : Way →+ JointG) (hf : ∀ a, f (iG • a) = iG • f a)

include hf in

/-- An additive map that turns forward with the knock moves with every Gaussian multiple. -/
theorem moves_with_every_multiple (c : G) (a : Way) : f (c • a) = c • f a := by
  have hc : c = (c.re : G) + (c.im : G) * iG := by
    ext <;> simp [iG]
  have hsplit : c • a = c.re • a + c.im • (iG • a) := by
    conv_lhs => rw [hc]
    rw [add_smul, mul_smul]
    simp [Int.cast_smul_eq_zsmul]
  rw [hsplit, map_add, map_zsmul, map_zsmul, hf]
  conv_rhs => rw [hc]
  rw [add_smul, mul_smul]
  simp [Int.cast_smul_eq_zsmul]

end Scalars

theorem way_decomp (a : Way) : a = ∑ s, a s • unitWay s := by
  funext k
  simp [unitWay, Finset.sum_apply, Pi.single_apply]

/-- **1. Pairs, each entry read from its own block.** Under the frame and (S), the joint is the
fixed reading of the pair, with the four values on the unit ways. -/
theorem the_joint_reads_through_the_pair (B : Way → Way → JointG) (hS : ReadsSums B)
    (hF : Frame B) (a b : Way) :
    B a b = readThrough (fun s t => B (unitWay s) (unitWay t)) (outer a b) := by
  -- B as additive maps in each argument
  let Bl : Way → (Way →+ JointG) := fun a => AddMonoidHom.mk' (B a) (hS.right a)
  let Br : Way → (Way →+ JointG) := fun b => AddMonoidHom.mk' (fun a => B a b) (fun a a' => hS.left a a' b)
  have hr : ∀ (c : G) (a b : Way), B (c • a) b = c • B a b := fun c a b =>
    moves_with_every_multiple (Br b) (fun a => hF.first a b) c a
  have hl : ∀ (c : G) (a b : Way), B a (c • b) = c • B a b := fun c a b =>
    moves_with_every_multiple (Bl a) (fun b => hF.second a b) c b
  have expand_a : ∀ b, B a b = ∑ s, a s • B (unitWay s) b := by
    intro b
    conv_lhs => rw [way_decomp a]
    rw [show B (∑ s, a s • unitWay s) b = Br b (∑ s, a s • unitWay s) from rfl, map_sum]
    simp only [Br, AddMonoidHom.mk'_apply, hr]
  have expand_b : ∀ s, B (unitWay s) b = ∑ t, b t • B (unitWay s) (unitWay t) := by
    intro s
    conv_lhs => rw [way_decomp b]
    rw [show B (unitWay s) (∑ t, b t • unitWay t) = Bl (unitWay s) (∑ t, b t • unitWay t) from rfl,
      map_sum]
    simp only [Bl, AddMonoidHom.mk'_apply, hl]
  rw [expand_a]
  simp only [readThrough, outer]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [expand_b s, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [smul_smul]

/-- **2. One quarter turn shared.** -/
theorem the_turn_is_shared (B : Way → Way → JointG) (hF : Frame B) (a b : Way) :
    B (iG • a) b = B a (iG • b) := by
  rw [hF.first, hF.second]

/-- **3. Nothing more.** Pairs read alike as pairs are read alike by the joint. -/
theorem nothing_more_than_the_pair (B : Way → Way → JointG) (hS : ReadsSums B) (hF : Frame B)
    (a b a' b' : Way) (h : outer a b = outer a' b') : B a b = B a' b' := by
  rw [the_joint_reads_through_the_pair B hS hF a b, the_joint_reads_through_the_pair B hS hF a' b', h]

/-- The pair itself reads sums and meets the frame. -/
theorem the_pair_meets_the_frame : ReadsSums outer ∧ Frame outer := by
  refine ⟨⟨fun a a' b => ?_, fun a b b' => ?_⟩, ⟨fun a b => ?_, fun a b => ?_⟩⟩ <;>
    (funext s t; simp [outer]; ring)

/-- Read through its own values on the unit ways, a joint is itself. -/
theorem readThrough_units (J : JointG) :
    readThrough (fun s t => outer (unitWay s) (unitWay t)) J = J := by
  funext u v
  fin_cases u <;> fin_cases v <;>
    simp [readThrough, outer, unitWay, Fin.sum_univ_two, Pi.single_apply]

/-- Normalised on the unit ways, the joint is the pair exactly. -/
theorem normalised_the_joint_is_the_pair (B : Way → Way → JointG) (hS : ReadsSums B) (hF : Frame B)
    (hU : ∀ s t, B (unitWay s) (unitWay t) = outer (unitWay s) (unitWay t)) (a b : Way) :
    B a b = outer a b := by
  rw [the_joint_reads_through_the_pair B hS hF a b]
  simp only [hU]
  exact readThrough_units _

theorem the_mirror_reads_sums_and_the_first_clause :
    ReadsSums mirror ∧ ∀ a b, mirror (iG • a) b = iG • mirror a b := by
  refine ⟨⟨fun a a' b => ?_, fun a b b' => ?_⟩, fun a b => ?_⟩ <;>
    (funext s t; simp [mirror]; ring)

theorem the_mirror_fails_the_second_clause : ¬ Frame mirror := by
  intro h
  have := congrFun (congrFun (h.second (unitWay 0) (unitWay 0)) 0) 0
  have h2 := congrArg Zsqrtd.im this
  simp [mirror, unitWay, iG] at h2

/-- **Control: holding the pair is a further condition.** The joint that reads every pair as nought
reads sums and meets the frame. So the frame and (S) give "the pair and nothing more", not "the pair
kept": that needs the joint to keep the pair, for instance its values on the unit ways to be the unit
joints (`normalised_the_joint_is_the_pair`). -/
theorem the_nought_joint_meets_the_frame : ReadsSums (fun _ _ => (0 : JointG)) ∧
    Frame (fun _ _ => (0 : JointG)) := by
  refine ⟨⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩, ⟨fun _ _ => by simp, fun _ _ => by simp⟩⟩

open APFPaper6.TwoWays APFPaper6.TurnRule3

/-- **4. The master's `pairOf` is the pair of the two ways' Gaussian parts.** -/
theorem pairOf_is_the_outer_product (a b : Num4) : toJoint (pairOf a b) = outer (toWay a) (toWay b) := by
  funext s t
  fin_cases s <;> fin_cases t <;>
    (ext <;> simp [toJoint, toWay, pairOf, cmul, outer]; ring)

/-- The master's common quarter turn is the knock: both parts times `i`. -/
theorem quarter_is_the_knock (b : Num4) : toWay (quarter b) = iG • toWay b := by
  funext s
  fin_cases s <;> (ext <;> simp [toWay, quarter, iG])

theorem jquarter_is_the_forward_turn (J : Joint2) : toJoint (jquarter J) = iG • toJoint J := by
  funext s t
  fin_cases s <;> fin_cases t <;> (ext <;> simp [toJoint, jquarter, quarter, iG])

/-- **P10 from the frame.** Every joint of two ways that reads sums and meets the frame is the fixed
reading of the master's `pairOf`, entry by entry; its turn is shared; it holds nothing the pair does
not; and normalised on the unit ways it is the pair. -/
theorem the_frame_gives_P10 (B : Way → Way → JointG) (hS : ReadsSums B) (hF : Frame B) :
    (∀ a b : Num4, B (toWay a) (toWay b) =
        readThrough (fun s t => B (unitWay s) (unitWay t)) (toJoint (pairOf a b))) ∧
    (∀ a b : Num4, B (toWay (quarter a)) (toWay b) = B (toWay a) (toWay (quarter b))) ∧
    (∀ a b a' b' : Num4, pairOf a b = pairOf a' b' → B (toWay a) (toWay b) = B (toWay a') (toWay b')) := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b a' b' h => ?_⟩
  · rw [pairOf_is_the_outer_product]; exact the_joint_reads_through_the_pair B hS hF _ _
  · rw [quarter_is_the_knock, quarter_is_the_knock]; exact the_turn_is_shared B hF _ _
  · apply nothing_more_than_the_pair B hS hF
    rw [← pairOf_is_the_outer_product, ← pairOf_is_the_outer_product, h]

end APFSib.FrameP10

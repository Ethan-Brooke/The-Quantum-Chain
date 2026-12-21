/-
APF Foundation Ledger — research row (carried by the builder, 2026-12-21; not gated, not an installed count change)
name: APFSib_given_the_forward_clause_an_additive_reading_of_the_raw_joint_reads_sums_and_a_joint_that_holds_only_sums_of_pairs_keeps_the_pair_by_Orzech
title: Given the forward clause: an additive reading of the raw joint reads sums, and a joint that holds only sums of pairs keeps the pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet d295cad, 17cd862 and the check of 13:45, 21 December 2026; carried on her yes of MSG 646 §5 and
 the author's "Yes - proceed as advised" of 15:00. The bound name that the gate reserves is renamed V. Definitions and
 theorems stand in separate files; no statement is changed.
status: PROVED (standard axioms).
statement: in words, with the forward clause given.
 1. Any additive reading of the raw joint (row 557's raw4, block by block) reads sums of either way as sums.
 2. If every joint is a sum of the joint's values at pairs, the fixed reading is onto, and so one to one (Orzech).
 3. So under the three conditions the joint keeps the pair exactly, and two pairs are read alike exactly when pairOf
    agrees on them.
 4. The fold of the raw joint meets all three.
note: Given the forward clause, the raw reading and the reading of sums are equivalent (Auditor 246, Scope246b), so
 the raw reading is no independent source. The second condition generates the whole stated target; a smaller target
 may forget entries. P10 stays counted, once, at pairOf.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AJointOfTwoWaysThatTurnsForwardWithEitherWayAndReadsSumsItsRawJointAndASmallerCarrier
import Theorems.Thm_APFSib_with_sums_read_as_sums_the_forward_clause_at_the_joint_makes_every_joint_one_fixed_reading_of_pairOf_it_restates_P10s_turn_and_does_not_derive_it
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.OrzechProperty
import Mathlib.LinearAlgebra.Span.Basic

set_option autoImplicit false

namespace APFSib.FrameP10Residue

open APFSib.FrameP10

open scoped BigOperators

theorem rawW_add_left (a a' b : Way) : rawW (a + a') b = rawW a b + rawW a' b := by
  funext s t
  simp only [rawW, rawBlock, Pi.add_apply]
  ext <;> simp <;> ring

theorem rawW_add_right (a b b' : Way) : rawW a (b + b') = rawW a b + rawW a b' := by
  funext s t
  simp only [rawW, rawBlock, Pi.add_apply]
  ext <;> simp <;> ring

/-- **(R) gives (S).** Any additive reading of the raw joint reads sums of either way as sums. -/
theorem a_raw_reading_reads_sums (F : (Fin 2 → Fin 2 → ℤ × ℤ × ℤ × ℤ) →+ JointG) :
    ReadsSums (fun a b => F (rawW a b)) :=
  ⟨fun a a' b => by rw [rawW_add_left, map_add], fun a b b' => by rw [rawW_add_right, map_add]⟩

open APFPaper6.TurnRule3 in
/-- The raw joint here is row 557's `raw4`, block by block. -/
theorem rawW_is_row_557s_raw_joint (a b : Num4) (s t : Fin 2) :
    let R := APFOccupant.RankFour.raw4 a b
    let blk := ![![R.b00, R.b01], ![R.b10, R.b11]] s t
    rawW (toWay a) (toWay b) s t = (blk.a, blk.b, blk.c, blk.d) := by
  fin_cases s <;> fin_cases t <;>
    simp [rawW, rawBlock, toWay, APFOccupant.RankFour.raw4, APFOccupant.RankFour.rawOf,
      APFOccupant.RankFour.top, APFOccupant.RankFour.bottom]

theorem onto_from_O (B : Way → Way → JointG) (hS : ReadsSums B) (hF : Frame B)
    (hO : HoldsOnlySumsOfPairs B) :
    Function.Surjective (readLin (fun s t => B (unitWay s) (unitWay t))) := by
  intro J
  have hle : AddSubmonoid.closure (Set.range fun p : Way × Way => B p.1 p.2) ≤
      (LinearMap.range (readLin (fun s t => B (unitWay s) (unitWay t)))).toAddSubmonoid := by
    rw [AddSubmonoid.closure_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact ⟨outer a b, (the_joint_reads_through_the_pair B hS hF a b).symm⟩
  exact hle (hO J)

/-- **(O) gives (N).** Onto, the fixed reading is one to one. -/
theorem onto_gives_one_to_one (B : Way → Way → JointG) (hS : ReadsSums B) (hF : Frame B)
    (hO : HoldsOnlySumsOfPairs B) :
    Function.Injective (readLin (fun s t => B (unitWay s) (unitWay t))) :=
  OrzechProperty.injective_of_surjective_endomorphism _ (onto_from_O B hS hF hO)

/-- **P10 from (F), (R) and (O).** For a joint that is an additive reading of the raw joint, meets
the frame and holds nothing but sums of pairs: it is a fixed one-to-one Gaussian-linear reading of
the pair; its turn is shared and forward; and two pairs are read alike exactly when they are alike. -/
theorem the_frame_R_and_O_give_P10 (F : (Fin 2 → Fin 2 → ℤ × ℤ × ℤ × ℤ) →+ JointG)
    (hF : Frame (fun a b => F (rawW a b)))
    (hO : HoldsOnlySumsOfPairs (fun a b => F (rawW a b))) :
    let B := fun a b => F (rawW a b)
    let L := readLin (fun s t => B (unitWay s) (unitWay t))
    (∀ a b, B a b = L (outer a b)) ∧ Function.Bijective L ∧
    (∀ a b, B (iG • a) b = B a (iG • b)) ∧
    (∀ a b a' b', B a b = B a' b' ↔ outer a b = outer a' b') := by
  intro B L
  have hS := a_raw_reading_reads_sums F
  have hread : ∀ a b, B a b = L (outer a b) := fun a b =>
    the_joint_reads_through_the_pair B hS hF a b
  have hinj := onto_gives_one_to_one B hS hF hO
  refine ⟨hread, ⟨hinj, onto_from_O B hS hF hO⟩, the_turn_is_shared B hF, fun a b a' b' => ?_⟩
  rw [hread, hread]
  exact hinj.eq_iff

/-- At P10's charge point: with the master's `pairOf`. -/
theorem at_pairOf (F : (Fin 2 → Fin 2 → ℤ × ℤ × ℤ × ℤ) →+ JointG)
    (hF : Frame (fun a b => F (rawW a b)))
    (hO : HoldsOnlySumsOfPairs (fun a b => F (rawW a b))) (a b a' b' : APFPaper6.TurnRule3.Num4) :
    F (rawW (toWay a) (toWay b)) = F (rawW (toWay a') (toWay b')) ↔
      APFPaper6.TwoWays.pairOf a b = APFPaper6.TwoWays.pairOf a' b' := by
  rw [(the_frame_R_and_O_give_P10 F hF hO).2.2.2, ← pairOf_is_the_outer_product,
    ← pairOf_is_the_outer_product]
  constructor
  · intro h
    -- toJoint is one to one
    have hinj : Function.Injective toJoint := by
      intro J K hJK
      have e00 := congrFun (congrFun hJK 0) 0
      have e01 := congrFun (congrFun hJK 0) 1
      have e10 := congrFun (congrFun hJK 1) 0
      have e11 := congrFun (congrFun hJK 1) 1
      simp only [toJoint, Matrix.cons_val_zero, Matrix.cons_val_one,
        Zsqrtd.mk.injEq] at e00 e01 e10 e11
      obtain ⟨J1, J2⟩ := J
      obtain ⟨K1, K2⟩ := K
      simp only [Prod.mk.injEq]
      exact ⟨APFPaper6.TurnRule3.Num4.ext e00.1 e00.2 e01.1 e01.2,
        APFPaper6.TurnRule3.Num4.ext e10.1 e10.2 e11.1 e11.2⟩
    exact hinj h
  · intro h; rw [h]

theorem foldW_rawW (a b : Way) : foldW (rawW a b) = outer a b := by
  funext s t
  ext <;> simp [foldW, rawW, rawBlock, outer] <;> ring

/-- **The premises can all be met.** The fold of the raw joint meets the frame and holds nothing but
sums of pairs; it reads every pair as `pairOf` does. -/
theorem the_fold_meets_F_and_O :
    Frame (fun a b => foldW (rawW a b)) ∧ HoldsOnlySumsOfPairs (fun a b => foldW (rawW a b)) := by
  have e : (fun a b => foldW (rawW a b)) = outer := by
    funext a b; exact foldW_rawW a b
  rw [e]
  refine ⟨the_pair_meets_the_frame.2, fun J => ?_⟩
  have hJ : J = ∑ s, ∑ t, outer (J s t • unitWay s) (unitWay t) := by
    funext u v
    fin_cases u <;> fin_cases v <;>
      simp [outer, unitWay, Fin.sum_univ_two, Pi.single_apply]
  rw [hJ]
  refine AddSubmonoid.sum_mem _ (fun s _ => AddSubmonoid.sum_mem _ (fun t _ => ?_))
  exact AddSubmonoid.subset_closure ⟨(J s t • unitWay s, unitWay t), rfl⟩

end APFSib.FrameP10Residue

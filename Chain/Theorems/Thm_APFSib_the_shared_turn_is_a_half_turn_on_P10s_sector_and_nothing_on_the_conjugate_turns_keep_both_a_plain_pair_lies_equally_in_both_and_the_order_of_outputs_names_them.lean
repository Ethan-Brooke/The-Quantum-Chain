/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_the_shared_turn_is_a_half_turn_on_P10s_sector_and_nothing_on_the_conjugate_turns_keep_both_a_plain_pair_lies_equally_in_both_and_the_order_of_outputs_names_them
title: P10 and one shared link field. Over the whole numbers the joint of two ways has two sectors: P10's, where
 turning either way is the same, and the conjugate, where turning one is turning the other back. The shared turn is a
 half turn on P10's sector and nothing on the conjugate. Turns of either way and gauge changes of a shared field or of
 each way's own keep both sectors. P10's sector of a plain pair is the chain's pairOf; the conjugate sector is pairOf
 with the second way conjugated; a plain pair lies in both with equal size. Reading one way's outputs in the other
 order swaps the sectors
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 17:11: "lets return to our atoms in the seam"; 17:15: "yes", to this seat's
 proposal to test Sib 561's lead: one link field read by both ways, with record 200's one order of outputs.
status: theorems on this seat's supplied definitions (the companion file) and on APFPaper6.TwoWays.quarter, pairOf,
 cmul and jcmul. Research under record 196; no count change.
statement: in words.
 1. The knock taken twice is the half turn; so is its mirror.
 2. The shared turn taken twice does nothing.
 3. P10's sector is exactly where the shared turn is the half turn.
 4. The conjugate sector is exactly where the shared turn does nothing.
 5. Every joint, doubled, is a part in P10's sector plus a part in the conjugate sector.
 6. Turning the first way n quarter turns and the second m commutes with the shared turn, so it keeps each sector.
 7. So a gauge change of one link field read by both ways, or of each way's own, keeps each sector at every pair of
    places; and at one place one quarter turn of the shared field is the shared turn.
 8. The shared turn on a plain pair turns both ways.
 9. P10's part of a plain pair, read as a joint, is the chain's pairOf a b; the conjugate part is pairOf a (bar b).
 10. In the chain's own joint the shared turn is the half turn (pairOf of both ways turned is minus pairOf), and with
     the second way conjugated it does nothing.
 11. A plain pair lies in the two sectors with equal size: each part has twice the size of the pair, and the pair's
     size is the product of the two ways' sizes.
 12. Reading the second way's outputs in the other order (each part's two outputs exchanged) is undone by itself,
     turns the knock into its reverse, and swaps the two sectors.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. What this does not do: it does not rebuild
 APFOne.Quarter's ticks through one shared link field; it types the joint's side of that world (a tick through a link
 is a power of the knock on the way that moves, items 6 and 7). It does not identify the real joint with any joint on
 file beyond items 9 and 10.
-/
import Definitions.Def_APFSib_TheRealJointOfTwoWaysTheSharedTurnItsTwoSectorsAndTheOtherOrderOfOutputs

set_option autoImplicit false

namespace APFSib.TheSharedTurnAndTheTwoSectors

open APFPaper6.TurnRule3 APFPaper6.TwoWays Matrix

/-- 1. The knock taken twice is the half turn. -/
theorem the_knock_twice_is_the_half_turn : knockM * knockM = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [knockM, Matrix.mul_apply, Fin.sum_univ_four]

/-- 1'. So is its mirror. -/
theorem the_mirrored_knock_twice_is_the_half_turn : knockMᵀ * knockMᵀ = -1 := by
  rw [← Matrix.transpose_mul, the_knock_twice_is_the_half_turn, Matrix.transpose_neg, Matrix.transpose_one]

/-- 2. The shared turn taken twice does nothing. -/
theorem the_shared_turn_twice_does_nothing (X : Matrix (Fin 4) (Fin 4) ℤ) :
    sharedTurn (sharedTurn X) = X := by
  unfold sharedTurn
  calc knockM * (knockM * X * knockMᵀ) * knockMᵀ
      = (knockM * knockM) * X * (knockMᵀ * knockMᵀ) := by simp only [Matrix.mul_assoc]
    _ = X := by
      rw [the_knock_twice_is_the_half_turn, the_mirrored_knock_twice_is_the_half_turn]
      simp

/-- The shared turn of a difference. -/
theorem the_shared_turn_of_a_difference (X Y : Matrix (Fin 4) (Fin 4) ℤ) :
    sharedTurn (X - Y) = sharedTurn X - sharedTurn Y := by
  unfold sharedTurn
  rw [Matrix.mul_sub, Matrix.sub_mul]

/-- The shared turn of a sum. -/
theorem the_shared_turn_of_a_sum (X Y : Matrix (Fin 4) (Fin 4) ℤ) :
    sharedTurn (X + Y) = sharedTurn X + sharedTurn Y := by
  unfold sharedTurn
  rw [Matrix.mul_add, Matrix.add_mul]

/-- 3. P10's sector is exactly where the shared turn is the half turn. -/
theorem P10s_sector_is_where_the_shared_turn_is_the_half_turn (X : Matrix (Fin 4) (Fin 4) ℤ) :
    InP10Sector X ↔ sharedTurn X = -X := by
  unfold InP10Sector sharedTurn
  constructor
  · intro h
    rw [h, Matrix.mul_assoc, the_mirrored_knock_twice_is_the_half_turn]
    simp
  · intro h
    have h2 : knockM * X * knockMᵀ * knockMᵀ = -X * knockMᵀ := by rw [h]
    rw [Matrix.mul_assoc (knockM * X), the_mirrored_knock_twice_is_the_half_turn] at h2
    simpa using h2

/-- 4. The conjugate sector is exactly where the shared turn does nothing. -/
theorem the_conjugate_sector_is_where_the_shared_turn_does_nothing (X : Matrix (Fin 4) (Fin 4) ℤ) :
    InConjSector X ↔ sharedTurn X = X := by
  unfold InConjSector sharedTurn
  constructor
  · intro h
    rw [h, Matrix.neg_mul, Matrix.mul_assoc, the_mirrored_knock_twice_is_the_half_turn]
    simp
  · intro h
    have h2 : knockM * X * knockMᵀ * knockMᵀ = X * knockMᵀ := by rw [h]
    rw [Matrix.mul_assoc (knockM * X), the_mirrored_knock_twice_is_the_half_turn] at h2
    simp at h2
    rw [← h2, neg_neg]

/-- 5. Every joint, doubled, is a part in P10's sector plus a part in the conjugate sector. -/
theorem every_joint_doubled_is_a_part_in_each_sector (X : Matrix (Fin 4) (Fin 4) ℤ) :
    (2 : ℤ) • X = (X - sharedTurn X) + (X + sharedTurn X) ∧
      InP10Sector (X - sharedTurn X) ∧ InConjSector (X + sharedTurn X) := by
  refine ⟨by rw [two_smul]; abel, ?_, ?_⟩
  · rw [P10s_sector_is_where_the_shared_turn_is_the_half_turn, the_shared_turn_of_a_difference,
      the_shared_turn_twice_does_nothing, neg_sub]
  · rw [the_conjugate_sector_is_where_the_shared_turn_does_nothing, the_shared_turn_of_a_sum,
      the_shared_turn_twice_does_nothing, add_comm]

/-- 6. Turning the first way n quarter turns and the second m commutes with the shared turn. -/
theorem turning_each_way_commutes_with_the_shared_turn (X : Matrix (Fin 4) (Fin 4) ℤ) (n m : ℕ) :
    sharedTurn (knockM ^ n * X * (knockM ^ m)ᵀ) = knockM ^ n * sharedTurn X * (knockM ^ m)ᵀ := by
  have hc : knockM * knockM ^ n = knockM ^ n * knockM := (pow_mul_comm' knockM n).symm
  have hcT : (knockM ^ m)ᵀ * knockMᵀ = knockMᵀ * (knockM ^ m)ᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, pow_mul_comm']
  unfold sharedTurn
  calc knockM * (knockM ^ n * X * (knockM ^ m)ᵀ) * knockMᵀ
      = (knockM * knockM ^ n) * X * ((knockM ^ m)ᵀ * knockMᵀ) := by simp only [Matrix.mul_assoc]
    _ = (knockM ^ n * knockM) * X * (knockMᵀ * (knockM ^ m)ᵀ) := by rw [hc, hcT]
    _ = knockM ^ n * (knockM * X * knockMᵀ) * (knockM ^ m)ᵀ := by simp only [Matrix.mul_assoc]

/-- 6'. So turns of either way keep each sector. -/
theorem turns_of_either_way_keep_each_sector (X : Matrix (Fin 4) (Fin 4) ℤ) (n m : ℕ) :
    (InP10Sector X → InP10Sector (knockM ^ n * X * (knockM ^ m)ᵀ)) ∧
      (InConjSector X → InConjSector (knockM ^ n * X * (knockM ^ m)ᵀ)) := by
  constructor
  · intro h
    rw [P10s_sector_is_where_the_shared_turn_is_the_half_turn] at h ⊢
    rw [turning_each_way_commutes_with_the_shared_turn, h]
    simp
  · intro h
    rw [the_conjugate_sector_is_where_the_shared_turn_does_nothing] at h ⊢
    rw [turning_each_way_commutes_with_the_shared_turn, h]

/-- 7. A gauge change of one shared link field, or of each way's own, keeps each sector at every pair of places;
and at one place one quarter turn of the shared field is the shared turn. -/
theorem a_gauge_change_of_a_shared_field_or_of_each_ways_own_keeps_each_sector {ι : Type}
    (k k1 k2 : ι → ℕ) (F : ι → ι → Matrix (Fin 4) (Fin 4) ℤ) (p q : ι) :
    (InP10Sector (F p q) → InP10Sector (sharedGauge k F p q) ∧ InP10Sector (ownGauge k1 k2 F p q)) ∧
      (InConjSector (F p q) → InConjSector (sharedGauge k F p q) ∧ InConjSector (ownGauge k1 k2 F p q)) ∧
      (k p = 1 → sharedGauge k F p p = sharedTurn (F p p)) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun hp => ?_⟩
  · exact (turns_of_either_way_keep_each_sector (F p q) (k p) (k q)).1 h
  · exact (turns_of_either_way_keep_each_sector (F p q) (k1 p) (k2 q)).1 h
  · exact (turns_of_either_way_keep_each_sector (F p q) (k p) (k q)).2 h
  · exact (turns_of_either_way_keep_each_sector (F p q) (k1 p) (k2 q)).2 h
  · unfold sharedGauge sharedTurn
    rw [hp, pow_one]

/-- 8. The shared turn on a plain pair turns both ways. -/
theorem the_shared_turn_on_a_plain_pair_turns_both_ways (a b : Num4) :
    sharedTurn (plainPair a b) = plainPair (quarter a) (quarter b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sharedTurn, plainPair, vec, knockM, quarter, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.vecMulVec_apply, Matrix.vecHead, Matrix.vecTail]

/-- 9. P10's part of a plain pair, read as a joint, is the chain's pairOf a b. -/
theorem the_P10_part_of_a_plain_pair_is_the_chains_pairOf (a b : Num4) :
    readP10 (plainPair a b - sharedTurn (plainPair a b)) = pairOf a b := by
  rw [the_shared_turn_on_a_plain_pair_turns_both_ways]
  refine Prod.ext (Num4.ext ?_ ?_ ?_ ?_) (Num4.ext ?_ ?_ ?_ ?_) <;>
    simp [readP10, plainPair, vec, quarter, pairOf, cmul]

/-- 9'. The conjugate part of a plain pair, read as a joint, is pairOf a (bar b). -/
theorem the_conjugate_part_of_a_plain_pair_is_pairOf_with_the_second_way_conjugated (a b : Num4) :
    readConj (plainPair a b + sharedTurn (plainPair a b)) = pairOf a (bar b) := by
  rw [the_shared_turn_on_a_plain_pair_turns_both_ways]
  refine Prod.ext (Num4.ext ?_ ?_ ?_ ?_) (Num4.ext ?_ ?_ ?_ ?_) <;>
    simp [readConj, plainPair, vec, quarter, pairOf, cmul, bar] <;> ring

/-- 10. In the chain's own joint the shared turn is the half turn, and with the second way conjugated it does
nothing. -/
theorem in_the_chains_joint_the_shared_turn_is_the_half_turn_and_on_the_conjugate_nothing (a b : Num4) :
    pairOf (quarter a) (quarter b) = jcmul (-1) 0 (pairOf a b) ∧
      pairOf (quarter a) (bar (quarter b)) = pairOf a (bar b) := by
  constructor
  · refine Prod.ext (Num4.ext ?_ ?_ ?_ ?_) (Num4.ext ?_ ?_ ?_ ?_) <;>
      simp [pairOf, cmul, quarter, jcmul]
  · refine Prod.ext (Num4.ext ?_ ?_ ?_ ?_) (Num4.ext ?_ ?_ ?_ ?_) <;>
      simp [pairOf, cmul, quarter, bar] <;> ring

/-- 11. A plain pair lies in the two sectors with equal size. -/
theorem a_plain_pair_lies_in_both_sectors_with_equal_size (a b : Num4) :
    size (plainPair a b - sharedTurn (plainPair a b)) = 2 * size (plainPair a b) ∧
      size (plainPair a b + sharedTurn (plainPair a b)) = 2 * size (plainPair a b) ∧
      size (plainPair a b) =
        (a.r * a.r + a.x * a.x + a.y * a.y + a.z * a.z) * (b.r * b.r + b.x * b.x + b.y * b.y + b.z * b.z) := by
  rw [the_shared_turn_on_a_plain_pair_turns_both_ways]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [size, plainPair, vec, quarter, Fin.sum_univ_four, Matrix.vecMulVec_apply] <;> ring

/-- 12. Reading the second way's outputs in the other order is undone by itself, turns the knock into its reverse,
and swaps the two sectors. -/
theorem reading_the_second_way_in_the_other_order_swaps_the_sectors (X : Matrix (Fin 4) (Fin 4) ℤ) :
    swapOrder * swapOrder = 1 ∧ swapOrder * knockM * swapOrder = -knockM ∧
      (InP10Sector (X * swapOrder) ↔ InConjSector X) := by
  have hS : swapOrder * swapOrder = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swapOrder, Matrix.mul_apply, Fin.sum_univ_four]
  have hSK : swapOrder * knockM * swapOrder = -knockM := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swapOrder, knockM, Matrix.mul_apply, Fin.sum_univ_four]
  have hKT : swapOrder * knockMᵀ = -(knockMᵀ * swapOrder) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swapOrder, knockM, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨hS, hSK, ?_⟩
  unfold InP10Sector InConjSector
  constructor
  · intro h
    have h2 : knockM * X * swapOrder = -(X * knockMᵀ) * swapOrder := by
      rw [Matrix.mul_assoc, h, Matrix.mul_assoc, hKT]
      simp [Matrix.mul_assoc]
    have h3 := congrArg (· * swapOrder) h2
    simpa [Matrix.mul_assoc, hS] using h3
  · intro h
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, hKT]
    simp [Matrix.mul_assoc]

end APFSib.TheSharedTurnAndTheTwoSectors

/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_at_the_K4_end_a_reading_of_the_raw_joint_with_both_knocks_one_quarter_turn_the_same_way_round_is_corner_by_corner_the_fold_so_it_reads_only_the_pairing
title: At the K4 end, a reading of the raw joint with both knocks one quarter turn the same way round is, corner by
 corner, the fold; so it reads only the pairing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 04:54 Pacific: "Yes", to restating the one-orientation result at the K4 end's
 pairOf, where each thing has two headings (Sib 565 §3.5; Seeker 230A's four corners). Built on row 556's raw joint of
 two two-heading ways (Raw4, its blocks, the two ways' knocks, the fold) and row 557 (the fold of the raw pair is the
 Paper 6 pair; both knocks fold to the joint's quarter turn). The basement as installed: "The raw form of the occupant
 has one orientation, the same in every occupant: it reads its two outputs the same way round." The author, 04:40, yes
 to both of Sib's readings (Sib 565).
status: theorems on supplied definitions (rows 556 and 557). A block reading is additive, given by its values on the
 four unit blocks. Research under record 196; no count change.
statement: in words.
 1. At the K4 end each way's knock done twice is the reverse of every block of the raw joint.
 2. A reading of one block onto two outputs, with both knocks one quarter turn read the same way round, is its value on
    the unit block times the fold.
 3. With the two knocks of opposite sense, it is its value on the unit block times the conjugate fold, and that reading
    remembers which way turned.
 4. Seeker 230A's single test, at every corner: with the first knock read as i, the second is read as i exactly when
    both knocks on the unit block reverse the reading.
 5. A reading of the whole raw joint made block by block, each block read with both knocks as i, takes both knocks
    to one quarter turn, depends only on the fold, and on raw pairs only on the Paper 6 pairing.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_the_raw_joint_of_two_ways_folds_onto_the_paper_6_joint_the_raw_pair_to_the_pair_both_knocks_to_its_quarter_turn_the_factor_of_two_kept_and_sibs_steps_on_it

set_option autoImplicit false

namespace APFSib.OneOrientationK4

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFOccupant.RankFour

/-- 1. Each way's knock done twice is the reverse of every block. -/
theorem each_ways_knock_twice_is_the_reverse_of_every_block (x : Joint) :
    knockA (knockA x) = neg x ∧ knockB (knockB x) = neg x := by
  constructor <;> ext <;> simp [knockA, knockB, neg]

/-- 1. So on the whole raw joint. -/
theorem each_ways_knock_twice_is_the_reverse_of_the_whole_raw_joint (R : Raw4) :
    knockFirst (knockFirst R) = ⟨neg R.b00, neg R.b01, neg R.b10, neg R.b11⟩ ∧
      knockSecond (knockSecond R) = ⟨neg R.b00, neg R.b01, neg R.b10, neg R.b11⟩ := by
  constructor <;> ext <;> simp [knockFirst, knockSecond, knockA, knockB, neg]

/-- 2. A block read with both knocks as i is its unit value times the fold. -/
theorem a_block_read_with_both_knocks_as_i_is_its_unit_value_times_the_fold (R : Joint → GaussianInt)
    (v0 v1 v2 v3 : GaussianInt)
    (hR : ∀ x : Joint, R x = (x.a : GaussianInt) * v0 + (x.b : GaussianInt) * v1 + (x.c : GaussianInt) * v2 +
      (x.d : GaussianInt) * v3)
    (h1 : ∀ x, R (knockA x) = ⟨0, 1⟩ * R x) (h2 : ∀ x, R (knockB x) = ⟨0, 1⟩ * R x) (x : Joint) :
    R x = v0 * fold x := by
  have hv1 : v1 = ⟨0, 1⟩ * v0 := by
    have e := h1 ⟨1, 0, 0, 0⟩
    rw [hR, hR] at e
    simpa [knockA] using e
  have hv2 : v2 = ⟨0, 1⟩ * v0 := by
    have e := h2 ⟨1, 0, 0, 0⟩
    rw [hR, hR] at e
    simpa [knockB] using e
  have hv3 : v3 = ⟨0, 1⟩ * v2 := by
    have e := h1 ⟨0, 0, 1, 0⟩
    rw [hR, hR] at e
    simpa [knockA] using e
  rw [hR, hv3, hv2, hv1]
  ext <;> simp [fold] <;> ring

/-- 3. Read with the knocks of opposite sense, a block is its unit value times the conjugate fold. -/
theorem a_block_read_with_the_knocks_of_opposite_sense_is_its_unit_value_times_the_conjugate_fold
    (R : Joint → GaussianInt) (v0 v1 v2 v3 : GaussianInt)
    (hR : ∀ x : Joint, R x = (x.a : GaussianInt) * v0 + (x.b : GaussianInt) * v1 + (x.c : GaussianInt) * v2 +
      (x.d : GaussianInt) * v3)
    (h1 : ∀ x, R (knockA x) = ⟨0, 1⟩ * R x) (h2 : ∀ x, R (knockB x) = ⟨0, -1⟩ * R x) (x : Joint) :
    R x = v0 * ⟨x.a + x.d, x.b - x.c⟩ := by
  have hv1 : v1 = ⟨0, 1⟩ * v0 := by
    have e := h1 ⟨1, 0, 0, 0⟩
    rw [hR, hR] at e
    simpa [knockA] using e
  have hv2 : v2 = ⟨0, -1⟩ * v0 := by
    have e := h2 ⟨1, 0, 0, 0⟩
    rw [hR, hR] at e
    simpa [knockB] using e
  have hv3 : v3 = ⟨0, 1⟩ * v2 := by
    have e := h1 ⟨0, 0, 1, 0⟩
    rw [hR, hR] at e
    simpa [knockA] using e
  rw [hR, hv3, hv2, hv1]
  ext <;> simp <;> ring

/-- 3. The conjugate fold remembers which way turned. -/
theorem the_conjugate_fold_remembers_which_way_turned :
    (⟨(knockA ⟨1, 0, 0, 0⟩).a + (knockA ⟨1, 0, 0, 0⟩).d, (knockA ⟨1, 0, 0, 0⟩).b - (knockA ⟨1, 0, 0, 0⟩).c⟩ :
      GaussianInt) ≠
      ⟨(knockB ⟨1, 0, 0, 0⟩).a + (knockB ⟨1, 0, 0, 0⟩).d, (knockB ⟨1, 0, 0, 0⟩).b - (knockB ⟨1, 0, 0, 0⟩).c⟩ := by
  intro h
  have := congrArg Zsqrtd.im h
  simp [knockA, knockB] at this

/-- 4. Seeker 230A's single test at a corner: with the first knock read as i, the second is read as i exactly when
both knocks on the unit block reverse the reading. -/
theorem at_every_corner_the_second_knock_is_i_exactly_when_both_knocks_on_the_unit_block_reverse_it
    (R : Joint → GaussianInt) (v0 v1 v2 v3 : GaussianInt)
    (hR : ∀ x : Joint, R x = (x.a : GaussianInt) * v0 + (x.b : GaussianInt) * v1 + (x.c : GaussianInt) * v2 +
      (x.d : GaussianInt) * v3)
    (h1 : ∀ x, R (knockA x) = ⟨0, 1⟩ * R x) :
    (∀ x, R (knockB x) = ⟨0, 1⟩ * R x) ↔ R (knockA (knockB ⟨1, 0, 0, 0⟩)) = -R ⟨1, 0, 0, 0⟩ := by
  constructor
  · intro h2
    rw [h1, h2]
    ext <;> simp
  · intro ht
    have hv1 : v1 = ⟨0, 1⟩ * v0 := by
      have e := h1 ⟨1, 0, 0, 0⟩
      rw [hR, hR] at e
      simpa [knockA] using e
    have hv3 : v3 = ⟨0, 1⟩ * v2 := by
      have e := h1 ⟨0, 0, 1, 0⟩
      rw [hR, hR] at e
      simpa [knockA] using e
    have hd : v3 = -v0 := by
      rw [hR, hR] at ht
      simpa [knockA, knockB] using ht
    have hv2 : v2 = ⟨0, 1⟩ * v0 := by
      have hi : (⟨0, 1⟩ : GaussianInt) * v2 = -v0 := by rw [← hv3, hd]
      calc v2 = -((⟨0, 1⟩ : GaussianInt) * ((⟨0, 1⟩ : GaussianInt) * v2)) := by ext <;> simp
        _ = -((⟨0, 1⟩ : GaussianInt) * -v0) := by rw [hi]
        _ = ⟨0, 1⟩ * v0 := by ring
    intro x
    rw [hR, hR, hv3, hv2, hv1]
    ext <;> simp [knockB] <;> ring

/-- 5. A reading of the whole raw joint made block by block, each block read with both knocks as i, takes both knocks
to one quarter turn, depends only on the fold, and on raw pairs only on the Paper 6 pairing. -/
theorem a_reading_of_the_raw_joint_with_both_knocks_as_i_block_by_block_reads_only_the_pairing
    (Rb : Fin 2 → Fin 2 → Joint → GaussianInt) (w : Fin 2 → Fin 2 → Fin 4 → GaussianInt)
    (hR : ∀ j k (x : Joint), Rb j k x = (x.a : GaussianInt) * w j k 0 + (x.b : GaussianInt) * w j k 1 +
      (x.c : GaussianInt) * w j k 2 + (x.d : GaussianInt) * w j k 3)
    (h1 : ∀ j k x, Rb j k (knockA x) = ⟨0, 1⟩ * Rb j k x) (h2 : ∀ j k x, Rb j k (knockB x) = ⟨0, 1⟩ * Rb j k x) :
    (∀ R : Raw4, Rb 0 0 (knockFirst R).b00 + Rb 0 1 (knockFirst R).b01 + Rb 1 0 (knockFirst R).b10 +
        Rb 1 1 (knockFirst R).b11 =
      Rb 0 0 (knockSecond R).b00 + Rb 0 1 (knockSecond R).b01 + Rb 1 0 (knockSecond R).b10 +
        Rb 1 1 (knockSecond R).b11) ∧
    (∀ R R' : Raw4, fold4 R = fold4 R' →
      Rb 0 0 R.b00 + Rb 0 1 R.b01 + Rb 1 0 R.b10 + Rb 1 1 R.b11 =
        Rb 0 0 R'.b00 + Rb 0 1 R'.b01 + Rb 1 0 R'.b10 + Rb 1 1 R'.b11) ∧
    (∀ a b a' b' : Num4, pairOf a b = pairOf a' b' →
      Rb 0 0 (raw4 a b).b00 + Rb 0 1 (raw4 a b).b01 + Rb 1 0 (raw4 a b).b10 + Rb 1 1 (raw4 a b).b11 =
        Rb 0 0 (raw4 a' b').b00 + Rb 0 1 (raw4 a' b').b01 + Rb 1 0 (raw4 a' b').b10 +
          Rb 1 1 (raw4 a' b').b11) := by
  have blk : ∀ j k x, Rb j k x = w j k 0 * fold x := fun j k x =>
    a_block_read_with_both_knocks_as_i_is_its_unit_value_times_the_fold (Rb j k) _ _ _ _ (hR j k) (h1 j k)
      (h2 j k) x
  have dep : ∀ R R' : Raw4, fold4 R = fold4 R' →
      Rb 0 0 R.b00 + Rb 0 1 R.b01 + Rb 1 0 R.b10 + Rb 1 1 R.b11 =
        Rb 0 0 R'.b00 + Rb 0 1 R'.b01 + Rb 1 0 R'.b10 + Rb 1 1 R'.b11 := by
    intro R R' h
    have e1 := congrArg (fun J : Joint2 => top J.1) h
    have e2 := congrArg (fun J : Joint2 => bottom J.1) h
    have e3 := congrArg (fun J : Joint2 => top J.2) h
    have e4 := congrArg (fun J : Joint2 => bottom J.2) h
    have f00 : fold R.b00 = fold R'.b00 := by
      simp [fold4, top, numOf] at e1
      exact Zsqrtd.ext e1.1 e1.2
    have f01 : fold R.b01 = fold R'.b01 := by
      simp [fold4, bottom, numOf] at e2
      exact Zsqrtd.ext e2.1 e2.2
    have f10 : fold R.b10 = fold R'.b10 := by
      simp [fold4, top, numOf] at e3
      exact Zsqrtd.ext e3.1 e3.2
    have f11 : fold R.b11 = fold R'.b11 := by
      simp [fold4, bottom, numOf] at e4
      exact Zsqrtd.ext e4.1 e4.2
    rw [blk, blk, blk, blk, blk 0 0 R'.b00, blk 0 1 R'.b01, blk 1 0 R'.b10, blk 1 1 R'.b11, f00, f01, f10, f11]
  refine ⟨?_, dep, ?_⟩
  · intro R
    simp only [knockFirst, knockSecond]
    rw [h1, h1, h1, h1, h2, h2, h2, h2]
  · intro a b a' b' h
    apply dep
    rw [the_fold_of_the_raw_pair_is_the_paper_6_pair, the_fold_of_the_raw_pair_is_the_paper_6_pair, h]

end APFSib.OneOrientationK4

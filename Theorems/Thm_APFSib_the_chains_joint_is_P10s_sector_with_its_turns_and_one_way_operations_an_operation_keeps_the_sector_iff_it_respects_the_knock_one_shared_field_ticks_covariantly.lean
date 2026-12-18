/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_the_chains_joint_is_P10s_sector_with_its_turns_and_one_way_operations_an_operation_keeps_the_sector_iff_it_respects_the_knock_one_shared_field_ticks_covariantly
title: P10, formalized further. The chain's joint is exactly P10's sector of the real joint, with its common quarter
 turn and its one-way operations actFirst and actSecond; the conjugate sector is a second copy. An operation on one
 way keeps P10's sector exactly when it respects the knock; one that reverses the knock carries each sector to the
 other. The chain's quarter turn, opOn, relay and the two parts of trueFrom respect the knock; bar reverses it. A
 tick drawn from two places through arrays that respect the knock keeps both sectors. Ticks of either way through
 one shared link field are gauge covariant, and on P10's sector the first way's tick is the chain's joint turned by
 the link
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 17:52: "Can we better formalize this?", of Closet 2b9f524 (Sib 583).
status: theorems on this seat's supplied definitions (both companion files) and on the chain's
 APFPaper6.TwoWays.quarter, pairOf, cmul, jquarter, opOn, actFirst, actSecond, APFPaper6.MarkWorld.relay and
 APFSib.Links.trueFrom. Research under record 196; no count change.
statement: in words.
 1. The knock four times does nothing.
 2. embedP10 lands in P10's sector, readP10 undoes it, and every array of P10's sector is embedP10 of its reading.
    The same for embedConj, readConj and the conjugate sector.
 3. The two sectors meet only in nought.
 4. A plain pair less its shared turn is embedP10 (pairOf a b); plus its shared turn, embedConj (pairOf a (bar b)).
 5. The chain's common quarter turn of a joint is, in P10's sector, the turn of the first way and the turn of the
    second; n of them is the knock n times. In the conjugate sector it is the turn of the first way.
 6. actFirst A B is opM A B on the first way, and actSecond A B is opM A B on the second, in P10's sector.
 7. The arrays are the chain's maps: knockM of quarter, barM of bar, opM of opOn, relayM of relay, and partOneM and
    partTwoM of trueFrom's two parts.
 8. relayM, partOneM, partTwoM, opM A B and every power of knockM respect the knock; barM reverses it.
 9. An array on the first way keeps P10's sector exactly when it respects the knock; so does an array on the second.
 10. An array that reverses the knock carries P10's sector into the conjugate one and the conjugate into P10's.
 11. A tick of the first way drawn from two places through arrays that respect the knock keeps each sector.
 12. Ticks of the first and of the second way through one shared link field are gauge covariant: a gauge change of
     the field and of the joint, then the tick, is the tick, then the gauge change.
 13. On P10's sector the first way's tick through a link of count n is the chain's joint turned by n quarter turns.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. That the chain's tickThrough is a
 two-source tick with the arrays of item 8 is read from its definition, not typed here.
-/
import Definitions.Def_APFSib_P10sSectorAsTheChainsJointTheArraysOfTheChainsMapsAndTicksThroughOneSharedLinkField
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace

set_option autoImplicit false

namespace APFSib.P10Formalized

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFSib.TheSharedTurnAndTheTwoSectors Matrix

theorem knock_twice : knockM * knockM = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [knockM, Matrix.mul_apply, Fin.sum_univ_four]

theorem mirrored_knock_twice : knockMᵀ * knockMᵀ = -1 := by
  rw [← Matrix.transpose_mul, knock_twice, Matrix.transpose_neg, Matrix.transpose_one]

/-- 1. The knock four times does nothing. -/
theorem the_knock_four_times_does_nothing : knockM ^ 4 = 1 := by
  show knockM ^ (2 + 2) = 1
  rw [pow_add, sq, knock_twice]
  simp

/-- 2. embedP10 lands in P10's sector. -/
theorem embedP10_lies_in_P10s_sector (J : Joint2) : InP10Sector (embedP10 J) := by
  unfold InP10Sector
  ext i j
  fin_cases i <;> fin_cases j <;> simp [knockM, embedP10, Matrix.mul_apply, Fin.sum_univ_four]

/-- 2. readP10 undoes embedP10. -/
theorem readP10_undoes_embedP10 (J : Joint2) : readP10 (embedP10 J) = J := by
  simp [readP10, embedP10]

/-- 2. Every array of P10's sector is embedP10 of its reading. -/
theorem every_array_of_P10s_sector_is_embedP10_of_its_reading (X : Matrix (Fin 4) (Fin 4) ℤ)
    (h : InP10Sector X) : embedP10 (readP10 X) = X := by
  unfold InP10Sector at h
  have r := fun i j => congrFun (congrFun h i) j
  have r00 := r 0 0
  have r01 := r 0 1
  have r02 := r 0 2
  have r03 := r 0 3
  have r20 := r 2 0
  have r21 := r 2 1
  have r22 := r 2 2
  have r23 := r 2 3
  simp [knockM, Matrix.mul_apply, Fin.sum_univ_four] at r00 r01 r02 r03 r20 r21 r22 r23
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embedP10, readP10] <;> linarith

/-- 2'. embedConj lands in the conjugate sector. -/
theorem embedConj_lies_in_the_conjugate_sector (J : Joint2) : InConjSector (embedConj J) := by
  unfold InConjSector
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [knockM, embedConj, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct]

/-- 2'. readConj undoes embedConj. -/
theorem readConj_undoes_embedConj (J : Joint2) : readConj (embedConj J) = J := by
  simp [readConj, embedConj]

/-- 2'. Every array of the conjugate sector is embedConj of its reading. -/
theorem every_array_of_the_conjugate_sector_is_embedConj_of_its_reading (X : Matrix (Fin 4) (Fin 4) ℤ)
    (h : InConjSector X) : embedConj (readConj X) = X := by
  unfold InConjSector at h
  have r := fun i j => congrFun (congrFun h i) j
  have r00 := r 0 0
  have r01 := r 0 1
  have r02 := r 0 2
  have r03 := r 0 3
  have r20 := r 2 0
  have r21 := r 2 1
  have r22 := r 2 2
  have r23 := r 2 3
  simp [knockM, Matrix.mul_apply, Fin.sum_univ_four] at r00 r01 r02 r03 r20 r21 r22 r23
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embedConj, readConj] <;> linarith

/-- 3. The two sectors meet only in nought. -/
theorem the_two_sectors_meet_only_in_nought (X : Matrix (Fin 4) (Fin 4) ℤ)
    (h1 : InP10Sector X) (h2 : InConjSector X) : X = 0 := by
  unfold InP10Sector at h1
  unfold InConjSector at h2
  have h3 : X * knockMᵀ = 0 := by
    rw [h1] at h2
    ext i j
    have := congrFun (congrFun h2 i) j
    simp only [Matrix.neg_apply] at this
    simp only [Matrix.zero_apply]
    linarith
  calc X = -(X * (knockMᵀ * knockMᵀ)) := by rw [mirrored_knock_twice]; simp
    _ = -(X * knockMᵀ * knockMᵀ) := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [h3]; simp

/-- 4. A plain pair less its shared turn is pairOf laid into P10's sector. -/
theorem a_plain_pair_less_its_shared_turn_is_pairOf_laid_in (a b : Num4) :
    plainPair a b - sharedTurn (plainPair a b) = embedP10 (pairOf a b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plainPair, vec, sharedTurn, knockM, embedP10, pairOf, cmul, Fin.sum_univ_four,
      Matrix.vecHead, Matrix.vecTail, Matrix.vecMul, dotProduct] <;> ring

/-- 4. A plain pair plus its shared turn is pairOf with the second way conjugated, laid into the conjugate sector. -/
theorem a_plain_pair_plus_its_shared_turn_is_pairOf_with_bar_laid_in (a b : Num4) :
    plainPair a b + sharedTurn (plainPair a b) = embedConj (pairOf a (bar b)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plainPair, vec, sharedTurn, knockM, embedConj, pairOf, cmul, bar, Fin.sum_univ_four,
      Matrix.vecHead, Matrix.vecTail, Matrix.vecMul, dotProduct] <;> ring

/-- 5. The chain's common quarter turn is, in P10's sector, the turn of the first way and of the second. -/
theorem the_chains_quarter_turn_is_the_turn_of_either_way_in_P10s_sector (J : Joint2) :
    embedP10 (jquarter J) = knockM * embedP10 J ∧ embedP10 (jquarter J) = embedP10 J * knockMᵀ := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [embedP10, jquarter, quarter, knockM, Matrix.mul_apply, Fin.sum_univ_four]

/-- 5. n of the chain's quarter turns is the knock n times, in P10's sector. -/
theorem n_quarter_turns_of_the_chains_joint_are_the_knock_n_times (J : Joint2) (n : ℕ) :
    embedP10 (jquarter^[n] J) = knockM ^ n * embedP10 J := by
  induction n generalizing J with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, (the_chains_quarter_turn_is_the_turn_of_either_way_in_P10s_sector J).1,
      ← Matrix.mul_assoc, ← pow_succ]

/-- 5'. In the conjugate sector the chain's quarter turn is the turn of the first way. -/
theorem in_the_conjugate_sector_the_chains_quarter_turn_is_the_first_ways (J : Joint2) :
    embedConj (jquarter J) = knockM * embedConj J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embedConj, jquarter, quarter, knockM, Matrix.mul_apply, Fin.sum_univ_four]

/-- 6. actFirst A B is opM A B on the first way, and actSecond A B is opM A B on the second, in P10's sector. -/
theorem actFirst_and_actSecond_are_opM_on_each_way_in_P10s_sector (A B : Num4) (J : Joint2) :
    embedP10 (actFirst A B J) = opM A B * embedP10 J ∧
      embedP10 (actSecond A B J) = embedP10 J * (opM A B)ᵀ := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [embedP10, actFirst, actSecond, opOn, APFPaper6.TurnRule3.nadd, cmul, opM, Matrix.mul_apply,
        Fin.sum_univ_four] <;> ring

/-- 7. The arrays are the chain's maps. -/
theorem the_arrays_are_the_chains_maps (q a b A B : Num4) :
    vec (quarter q) = knockM *ᵥ vec q ∧ vec (bar q) = barM *ᵥ vec q ∧
      vec (opOn A B q) = opM A B *ᵥ vec q ∧ vec (APFPaper6.MarkWorld.relay q) = relayM *ᵥ vec q ∧
      vec (APFSib.Links.trueFrom a b) = partOneM *ᵥ vec a + partTwoM *ᵥ vec b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · funext i
    fin_cases i <;>
      simp [vec, quarter, bar, opOn, APFPaper6.TurnRule3.nadd, cmul, APFPaper6.MarkWorld.relay,
        APFSib.Links.trueFrom, knockM, barM, opM, relayM, partOneM, partTwoM, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] <;> ring

/-- 8. relayM, partOneM, partTwoM, opM A B and every power of knockM respect the knock; barM reverses it. -/
theorem which_arrays_respect_the_knock (A B : Num4) (n : ℕ) :
    relayM * knockM = knockM * relayM ∧ partOneM * knockM = knockM * partOneM ∧
      partTwoM * knockM = knockM * partTwoM ∧ opM A B * knockM = knockM * opM A B ∧
      knockM ^ n * knockM = knockM * knockM ^ n ∧ barM * knockM = -(knockM * barM) := by
  refine ⟨?_, ?_, ?_, ?_, pow_mul_comm' knockM n, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [relayM, partOneM, partTwoM, opM, barM, knockM, Matrix.mul_apply, Fin.sum_univ_four]

/-- 9. An array on the first way keeps P10's sector exactly when it respects the knock. -/
theorem an_array_on_the_first_way_keeps_P10s_sector_iff_it_respects_the_knock (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (∀ X, InP10Sector X → InP10Sector (A * X)) ↔ A * knockM = knockM * A := by
  have hb : InP10Sector barM := by
    unfold InP10Sector
    ext i j
    fin_cases i <;> fin_cases j <;> simp [knockM, barM, Matrix.mul_apply, Fin.sum_univ_four]
  have hbb : barM * barM = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [barM, Matrix.mul_apply, Fin.sum_univ_four]
  constructor
  · intro h
    have h1 := h barM hb
    unfold InP10Sector at h1 hb
    have e : knockM * A * barM = A * knockM * barM := by
      rw [Matrix.mul_assoc, h1, Matrix.mul_assoc, ← hb, ← Matrix.mul_assoc]
    have e2 := congrArg (· * barM) e
    simp only [Matrix.mul_assoc, hbb, Matrix.mul_one] at e2
    exact e2.symm
  · intro hA X hX
    unfold InP10Sector at hX ⊢
    rw [← Matrix.mul_assoc, ← hA, Matrix.mul_assoc, hX, Matrix.mul_assoc]

/-- 9. An array on the second way keeps P10's sector exactly when it respects the knock. -/
theorem an_array_on_the_second_way_keeps_P10s_sector_iff_it_respects_the_knock (B : Matrix (Fin 4) (Fin 4) ℤ) :
    (∀ X, InP10Sector X → InP10Sector (X * Bᵀ)) ↔ B * knockM = knockM * B := by
  have hb : InP10Sector barM := by
    unfold InP10Sector
    ext i j
    fin_cases i <;> fin_cases j <;> simp [knockM, barM, Matrix.mul_apply, Fin.sum_univ_four]
  have hbb : barM * barM = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [barM, Matrix.mul_apply, Fin.sum_univ_four]
  constructor
  · intro h
    have h1 := h barM hb
    unfold InP10Sector at h1 hb
    have e : barM * (knockMᵀ * Bᵀ) = barM * (Bᵀ * knockMᵀ) := by
      rw [← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, h1, Matrix.mul_assoc]
    have e2 := congrArg (barM * ·) e
    simp only [← Matrix.mul_assoc, hbb, Matrix.one_mul] at e2
    have e3 := congrArg Matrix.transpose e2
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at e3
    exact e3
  · intro hB X hX
    unfold InP10Sector at hX ⊢
    rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
      hB]

/-- 10. An array that reverses the knock carries each sector to the other. -/
theorem an_array_that_reverses_the_knock_carries_each_sector_to_the_other (A X : Matrix (Fin 4) (Fin 4) ℤ)
    (hA : A * knockM = -(knockM * A)) :
    (InP10Sector X → InConjSector (A * X)) ∧ (InConjSector X → InP10Sector (A * X)) := by
  have hA' : knockM * A = -(A * knockM) := by rw [hA, neg_neg]
  constructor
  · intro hX
    unfold InP10Sector at hX
    unfold InConjSector
    rw [← Matrix.mul_assoc, hA', Matrix.neg_mul, Matrix.mul_assoc, hX, Matrix.mul_assoc]
  · intro hX
    unfold InConjSector at hX
    unfold InP10Sector
    rw [← Matrix.mul_assoc, hA', Matrix.neg_mul, Matrix.mul_assoc, hX, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- 11. A tick of the first way drawn from two places through arrays that respect the knock keeps each sector. -/
theorem a_two_source_tick_through_arrays_that_respect_the_knock_keeps_each_sector {ι : Type}
    (A B : ι → Matrix (Fin 4) (Fin 4) ℤ) (s t : ι → ι) (F : ι → ι → Matrix (Fin 4) (Fin 4) ℤ) (p q : ι)
    (hA : A p * knockM = knockM * A p) (hB : B p * knockM = knockM * B p) :
    (InP10Sector (F (s p) q) → InP10Sector (F (t p) q) → InP10Sector (twoSourceTick A B s t F p q)) ∧
      (InConjSector (F (s p) q) → InConjSector (F (t p) q) → InConjSector (twoSourceTick A B s t F p q)) := by
  constructor
  · intro h1 h2
    unfold InP10Sector at h1 h2 ⊢
    unfold twoSourceTick
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← hA, Matrix.mul_assoc, h1, ← Matrix.mul_assoc knockM,
      ← hB, Matrix.mul_assoc (B p), h2, Matrix.mul_assoc, Matrix.mul_assoc]
  · intro h1 h2
    unfold InConjSector at h1 h2 ⊢
    unfold twoSourceTick
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← hA, Matrix.mul_assoc, h1, ← Matrix.mul_assoc knockM,
      ← hB, Matrix.mul_assoc (B p), h2, Matrix.mul_neg, Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_assoc, neg_add]

theorem the_gauge_links_undo_the_gauge {ι : Type} (s : ι → ι) (g L : ι → ℕ) (p : ι) :
    knockM ^ (gaugeLinks s g L p) * knockM ^ (g (s p)) = knockM ^ (g p) * knockM ^ (L p) := by
  unfold gaugeLinks
  rw [← pow_add, ← pow_add, show L p + g p + 3 * g (s p) + g (s p) = (g p + L p) + 4 * g (s p) by ring, pow_add,
    pow_mul, the_knock_four_times_does_nothing, one_pow, Matrix.mul_one]

/-- 12. Ticks of either way through one shared link field are gauge covariant. -/
theorem ticks_through_one_shared_link_field_are_gauge_covariant {ι : Type} (s : ι → ι) (g L : ι → ℕ)
    (F : ι → ι → Matrix (Fin 4) (Fin 4) ℤ) (p q : ι) :
    tickFirstShared s (gaugeLinks s g L) (sharedGauge g F) p q = sharedGauge g (tickFirstShared s L F) p q ∧
      tickSecondShared s (gaugeLinks s g L) (sharedGauge g F) p q =
        sharedGauge g (tickSecondShared s L F) p q := by
  constructor
  · unfold tickFirstShared sharedGauge
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, the_gauge_links_undo_the_gauge, Matrix.mul_assoc (knockM ^ g p)]
  · unfold tickSecondShared sharedGauge
    simp only [Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, the_gauge_links_undo_the_gauge]

/-- 13. On P10's sector the first way's tick through a link of count n is the chain's joint turned n times. -/
theorem on_P10s_sector_the_first_ways_tick_is_the_chains_joint_turned_by_the_link {ι : Type} (s : ι → ι)
    (L : ι → ℕ) (G : ι → ι → Joint2) (p q : ι) :
    tickFirstShared s L (fun p' q' => embedP10 (G p' q')) p q = embedP10 (jquarter^[L p] (G (s p) q)) := by
  unfold tickFirstShared
  rw [n_quarter_turns_of_the_chains_joint_are_the_knock_n_times]

end APFSib.P10Formalized

/-
name: APFAuditor_on_two_axes_pooled_a_question_of_share_one_half_may_have_the_number_one_or_nought_under_the_four_conditions_of_chances
title: On two axes pooled a question of share one half may have the number one or nought under the four conditions of chances
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 292, checks on the closing theorem and on equal shares, Closet 994fea0da, auditor/292/check, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. axis: for two rings, one family of preparations along each axis. projector: the question that returns just one family.
 2. witness: a pooled state of the two axes, and a question of share one half on it, with two sets of numbers that meet all four conditions, one giving it one and the other nought.
note: A limit on what the four conditions say of a recorded mixture. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Theorems.Thm_APFAuditor_a_question_certain_on_a_pool_of_families_is_certain_on_each_part_so_the_four_conditions_of_chances_do_not_fix_the_numbers_on_a_pool
import Definitions.Def_APFAuditor_TwoStatesPooledTheirMassesAndTheShareAsAnAnswer

set_option autoImplicit false

namespace APFAuditor.Pair292

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant APFAuditor.Mix292

variable (eps : ℝ) (heps : 0 < eps) (T : Outs 2 → List (Hold 2)) (hT : ∀ o, Tests (T o) o)

theorem axis (i : Fin 2) : ∃ P : Prep 2, ∀ j, famNum P.1 j = if j = i then 2 else 0 := by
  obtain ⟨p,hp⟩ := every_doubled_number_is_a_familys (fun j : Fin 2 => if j = i then 1 else 0)
  have eq : ∀ j, famNum p j = if j = i then 2 else 0 := by
    intro j
    rw [hp]
    by_cases h : j = i <;> simp [h]
  have ne : famNum p ≠ 0 := by
    intro e
    have t := eq i
    simp [e] at t
  exact ⟨⟨p,ne⟩,eq⟩

include heps hT in
theorem projector (P : Prep 2) : ∃ q : Question eps T, backOf q.N q.L q.E = rho [P.1] := by
  set R := rho [P.1]
  have pos : R.PosSemidef := rho_pos _
  have rat : Rational R := states_are_rational _
  have sq : R * R = R := one_familys_matrix_is_a_projection P
  have eq : (1 - R)ᴴ * (1 - R) = 1 - R := by
    rw [conjTranspose_sub, conjTranspose_one, pos.1, mul_sub, sub_mul, one_mul, mul_one, sub_mul, one_mul, sq]; abel
  have rem : (1 - R).PosSemidef := eq ▸ posSemidef_conjTranspose_mul_self _
  obtain ⟨L, E, hL, all, hE⟩ := every_rational_measurement_is_asked eps heps T hT 2 ![R, 1 - R]
    (fun o => by fin_cases o; exacts [pos, rem])
    (fun o => by fin_cases o; exacts [rat, Rational.one.sub rat]) (by simp [Fin.sum_univ_two])
  exact ⟨part eps heps T hT ⟨2, 1, L, E, le_rfl, hL, all⟩ (0 : Fin 2), hE 0⟩

theorem witness :
    ∃ (F : Kept 2) (q : Question eps T) (f g : Question eps T → ℝ),
      Chances eps heps T hT f F ∧ Chances eps heps T hT g F ∧ f q = 1 ∧ g q = 0 ∧ ans eps T F q = 1/2 ∧
        (∃ P Q R : Prep 2, ans eps T (alone P) q = 1 ∧ ans eps T (alone Q) q = 0 ∧
          ans eps T (alone R) q = 1/2) := by
  obtain ⟨P,hP⟩ := axis 0
  obtain ⟨Q,hQ⟩ := axis 1
  obtain ⟨q,hq⟩ := projector eps heps T hT P
  have a : ans eps T (alone P) q = 1 := by
    rw [ans, (the_share_is_a_trace eps heps T hT _ _ q.hN q.hL _ (alone P)).1, hq]
    change (rho [P.1] * rho [P.1]).trace.re = 1
    rw [one_familys_matrix_is_a_projection, show (rho [P.1]).trace = 1 from rho_trace (alone P), Complex.one_re]
  have b : ans eps T (alone Q) q = 0 := by
    rw [ans, (the_share_is_a_trace eps heps T hT _ _ q.hN q.hL _ (alone Q)).1, hq]
    change (rho [Q.1] * rho [P.1]).trace.re = 0
    have z : outerOf [Q.1] * outerOf [P.1] = 0 := by
      ext i j
      simp [outerOf, Matrix.mul_apply, vecMulVec_apply, hP, hQ]
    rw [rho, rho, smul_mul_smul_comm, z, smul_zero, trace_zero, Complex.zero_re]
  obtain ⟨c,d⟩ := APFAuditor.Mix292.both eps heps T hT (alone P) (alone Q)
  have sup : famNum (P.1 ++ Q.1) = famNum P.1 + famNum Q.1 := by simp [famNum]
  have big : famNum (P.1 ++ Q.1) ≠ 0 := by
    intro e
    have t := congrFun e 0
    simp [sup, hP, hQ] at t
  let R : Prep 2 := ⟨P.1 ++ Q.1,big⟩
  have half : ans eps T (alone R) q = 1/2 := by
    rw [ans, (the_share_is_a_trace eps heps T hT _ _ q.hN q.hL _ (alone R)).1, hq]
    change (rho [P.1 ++ Q.1] * rho [P.1]).trace.re = 1/2
    norm_num [rho, outerOf, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      vecMulVec_apply, sup, hP, hQ, ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im]
  refine ⟨_,q,_,_,c,d,a,b,?_,P,Q,R,a,b,half⟩
  have mp : mass (alone P) = 4 := by
    change (outerOf [P.1]).trace.re = 4
    norm_num [outerOf, Matrix.trace, Matrix.diag, Fin.sum_univ_two, vecMulVec_apply, hP]
  have mq : mass (alone Q) = 4 := by
    change (outerOf [Q.1]).trace.re = 4
    norm_num [outerOf, Matrix.trace, Matrix.diag, Fin.sum_univ_two, vecMulVec_apply, hQ]
  have e := pool eps heps T hT (alone P) (alone Q) q
  rw [mp,mq,a,b] at e
  linarith

end APFAuditor.Pair292

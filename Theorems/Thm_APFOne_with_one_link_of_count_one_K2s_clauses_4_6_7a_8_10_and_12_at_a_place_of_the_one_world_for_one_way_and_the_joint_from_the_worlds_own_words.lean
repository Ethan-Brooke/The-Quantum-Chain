/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_with_one_link_of_count_one_K2s_clauses_4_6_7a_8_10_and_12_at_a_place_of_the_one_world_for_one_way_and_the_joint_from_the_worlds_own_words
title: With one link of count one on each way, K2's clauses 4, 6, 7 (a), 8, 10 and 12 at a place of the one world, from the world's own words. Six ticks act at the origin by four times a turn of the two parts and the word with a making partway by four times a self-adjoint idempotent; each way's words act on a joint held at the origin by those matrices, one way after the other; the actions at a place, each read by a making, generate every complex map of the joint; and sixteen completed contexts, each way's word and making in turn, tell held joints apart exactly up to a complex multiple
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 12:06 Pacific: "Does the fix match physics? If so implement and
 proceed"; 11:06: "lets build a single one that holds all the rules". Call 35 (Sib's ruling record of 10:15).
 Passes 242, 244 and 245; Sib's K2 at a place, her clause 8 file and her clause 7 (a) file. This seat's script
 outside Lean (12:17 Pacific) that checked the sixteen-weight inversion numerically.
status: Every statement is about the SUPPLIED quarter-turn one world with one link of count one on each way, read
 at the origin, and about the maps of a joint at a place. Nothing is derived from the inputs. Places other than the
 origin and links other than the one link are not typed here.
statement: in words.
 1. With the link, six ticks act at the origin by Fmat and the word with a making partway by Pmat. A quarter of
    Fmat is a turn of the two parts that does not commute with the making; a quarter of Pmat is a self-adjoint
    idempotent that does not commute with it.
 2. A word run on a field that is nought everywhere leaves nought.
 3. Each way's word on the joint, read at the origin, is that word on each of the joint's numbers for the other
    way's side; from a joint held at the origin, the first way's word leaves nought wherever the second way is
    off the origin.
 4. So the two ways' words, one after the other, act on a joint held at the origin by the second way's matrix
    times the first way's, and the weight left where both makings keep it is a corner of the four complex numbers
    after those matrices.
 5. The four weights of one way give back the products of its two parts, and so the sixteen weights of the joint
    give back every product of its four numbers.
 6. Four complex numbers, not all nought, are complex multiples of each other exactly when their sixteen shares
    agree; so the world's sixteen record weights tell held joints apart exactly up to a complex multiple.
 7. The actions at a place with the link, each read by a making, generate every complex map of the joint, and what
    commutes with all of them is a real number plus a real multiple of the common quarter turn.
 8. The six clauses together at a place: clause 4, the algebra is everything and its centre is a + b times the
    quarter turn; clause 6, the adjoint for the weight form is the conjugate transpose, the partway word is its
    own adjoint, a quarter of six ticks is a turn, the quarter turn's adjoint is three of it, and the algebra holds
    every adjoint; clause 7 (a), for one way four shares and for the joint sixteen tell numbers apart exactly up
    to a complex multiple; clause 8, the two-ended score separates every map; clause 10, each making is a
    self-adjoint idempotent, and so is a quarter of the first way's partway word, which comes from the world's
    word at the origin and does not commute with the making, and every self-adjoint map is in the algebra;
    clause 12, each held joint gives a positive unital state whose value on a making is the share of the weight
    that making leaves.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, or any of its clauses, is discharged. Nothing here says a weight, a state or
 a share is a probability.
-/
import Definitions.Def_APFOne_OneWaysWordsThroughLinksAndTheWordsAtAPlaceWithOneLinkOfCountOneForOneWayAndTheJoint
import Theorems.Thm_APFOne_at_even_links_no_word_tells_a_ways_number_from_its_mirror_at_a_place_and_with_one_link_of_count_one_four_contexts_tell_it_apart_up_to_a_complex_multiple

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links Matrix Complex APFSib.Place

namespace APFOne.WithTheLink

theorem cpart_fluxNum (v : Num4) : cpart (APFOne.Mirror.fluxNum v) = Fmat *ᵥ cpart v := by
  funext i
  fin_cases i
  all_goals simp [cpart, APFOne.Mirror.fluxNum, Fmat, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff]
  all_goals constructor <;> ring

theorem cpart_fluxPartNum (v : Num4) : cpart (APFOne.Mirror.fluxPartNum v) = Pmat *ᵥ cpart v := by
  funext i
  fin_cases i
  all_goals simp [cpart, APFOne.Mirror.fluxPartNum, Pmat, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff]
  all_goals ring

theorem cpart_oneAt (c : Fin 4) (v : Num4) : cpart (oneAt c v) = ctxMat c *ᵥ cpart v := by
  fin_cases c
  · simp [oneAt, ctxMat]
  · simp [oneAt, ctxMat]
  · exact cpart_fluxNum v
  · exact cpart_fluxPartNum v

theorem oneWordThrough_at_the_origin (c : Fin 4) (v : Num4) :
    oneWordThrough (APFOne.Quarter.witnessLinks 1) c (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩ = oneAt c v := by
  fin_cases c
  · simp [oneWordThrough, oneAt, onlyAt]
  · simp [oneWordThrough, oneAt, onlyAt]
  · exact APFOne.Mirror.with_one_link_of_count_one_six_ticks_act_at_the_origin_by_fluxNum v
  · exact APFOne.Mirror.with_one_link_of_count_one_the_word_with_a_making_partway_acts_at_the_origin_by_fluxPartNum v

theorem relay_zero : APFPaper6.MarkWorld.relay ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp [APFPaper6.MarkWorld.relay]

theorem tickThrough_nought (k : Fin 3) (lnk : V3 → ZMod 4) :
    tickThrough k lnk (fun _ => (⟨0, 0, 0, 0⟩ : Num4)) = fun _ => ⟨0, 0, 0, 0⟩ := by
  funext p
  simp only [tickThrough, relay_zero, iPow_zero_num, trueFrom]

theorem makeAt_nought (q : V3) (s : Bool) :
    APFOne.AtAPlace.makeAt q s (fun _ => (⟨0, 0, 0, 0⟩ : Num4)) = fun _ => ⟨0, 0, 0, 0⟩ := by
  funext p
  cases s <;> by_cases h : p = q <;> simp [APFOne.AtAPlace.makeAt, onlyAt, h, APFPaper6.MarkWorld.partOn]

theorem oneWordThrough_nought (L : APFOne.Quarter.LinksQ) (c : Fin 4) :
    oneWordThrough L c (fun _ => (⟨0, 0, 0, 0⟩ : Num4)) ⟨0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  fin_cases c
  · rfl
  · rfl
  · show APFOne.Mirror.sixTicksThrough L (fun _ => (⟨0, 0, 0, 0⟩ : Num4)) ⟨0, 0, 0⟩ = _
    simp only [APFOne.Mirror.sixTicksThrough, tickThrough_nought]
  · show APFOne.Mirror.partwayThrough L (fun _ => (⟨0, 0, 0, 0⟩ : Num4)) ⟨0, 0, 0⟩ = _
    simp only [APFOne.Mirror.partwayThrough, tickThrough_nought, makeAt_nought]

theorem col1_tickFirstThrough (k : Fin 3) (lnk : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) (q : V3) :
    (fun p => (APFPaper6.TwoWaysGrid.swapJ (tickFirstThrough k lnk Ψ p q)).1) =
      tickThrough k lnk (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).1) := by
  funext p; simp only [tickFirstThrough, APFSib.Links.swapJ_swapJ]

theorem col2_tickFirstThrough (k : Fin 3) (lnk : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) (q : V3) :
    (fun p => (APFPaper6.TwoWaysGrid.swapJ (tickFirstThrough k lnk Ψ p q)).2) =
      tickThrough k lnk (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).2) := by
  funext p; simp only [tickFirstThrough, APFSib.Links.swapJ_swapJ]

theorem col1_madeFirstF (r : V3) (s : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField) (q : V3) :
    (fun p => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.madeFirstF r s Ψ p q)).1) =
      APFOne.AtAPlace.makeAt r s (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).1) :=
  (APFOne.AtAPlace.column_of_madeFirstF r s Ψ q).1

theorem col2_madeFirstF (r : V3) (s : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField) (q : V3) :
    (fun p => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.madeFirstF r s Ψ p q)).2) =
      APFOne.AtAPlace.makeAt r s (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).2) :=
  (APFOne.AtAPlace.column_of_madeFirstF r s Ψ q).2

theorem firstWord_at_the_origin (L : APFOne.Quarter.LinksQ) (c : Fin 4) (Ψ : APFPaper6.TwoWaysGrid.JField) (q : V3) :
    firstWordThrough L c Ψ ⟨0, 0, 0⟩ q = APFPaper6.TwoWaysGrid.swapJ
      (oneWordThrough L c (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).1) ⟨0, 0, 0⟩,
        oneWordThrough L c (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).2) ⟨0, 0, 0⟩) := by
  fin_cases c
  · exact (APFSib.Links.swapJ_swapJ _).symm
  · exact (APFSib.Links.swapJ_swapJ _).symm
  · show sixFirstThrough L Ψ ⟨0, 0, 0⟩ q = APFPaper6.TwoWaysGrid.swapJ
      (APFOne.Mirror.sixTicksThrough L _ _, APFOne.Mirror.sixTicksThrough L _ _)
    have h1 : (fun p => (APFPaper6.TwoWaysGrid.swapJ (sixFirstThrough L Ψ p q)).1) =
        APFOne.Mirror.sixTicksThrough L (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).1) := by
      simp only [sixFirstThrough, col1_tickFirstThrough, APFOne.Mirror.sixTicksThrough]
    have h2 : (fun p => (APFPaper6.TwoWaysGrid.swapJ (sixFirstThrough L Ψ p q)).2) =
        APFOne.Mirror.sixTicksThrough L (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).2) := by
      simp only [sixFirstThrough, col2_tickFirstThrough, APFOne.Mirror.sixTicksThrough]
    rw [← h1, ← h2]
    exact (APFSib.Links.swapJ_swapJ _).symm
  · show partwayFirstThrough L Ψ ⟨0, 0, 0⟩ q = APFPaper6.TwoWaysGrid.swapJ
      (APFOne.Mirror.partwayThrough L _ _, APFOne.Mirror.partwayThrough L _ _)
    have h1 : (fun p => (APFPaper6.TwoWaysGrid.swapJ (partwayFirstThrough L Ψ p q)).1) =
        APFOne.Mirror.partwayThrough L (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).1) := by
      simp only [partwayFirstThrough, col1_tickFirstThrough, col1_madeFirstF, APFOne.Mirror.partwayThrough]
    have h2 : (fun p => (APFPaper6.TwoWaysGrid.swapJ (partwayFirstThrough L Ψ p q)).2) =
        APFOne.Mirror.partwayThrough L (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).2) := by
      simp only [partwayFirstThrough, col2_tickFirstThrough, col2_madeFirstF, APFOne.Mirror.partwayThrough]
    rw [← h1, ← h2]
    exact (APFSib.Links.swapJ_swapJ _).symm

theorem secondWord_at_the_origin (L : APFOne.Quarter.LinksQ) (d : Fin 4) (Ψ : APFPaper6.TwoWaysGrid.JField) (p : V3) :
    secondWordThrough L d Ψ p ⟨0, 0, 0⟩ =
      (oneWordThrough L d (fun q => (Ψ p q).1) ⟨0, 0, 0⟩, oneWordThrough L d (fun q => (Ψ p q).2) ⟨0, 0, 0⟩) := by
  fin_cases d
  · rfl
  · rfl
  · rfl
  · rfl


theorem firstWord_off_the_column (L : APFOne.Quarter.LinksQ) (c : Fin 4) (J : APFPaper6.TwoWays.Joint2) (q : V3)
    (hq : q ≠ ⟨0, 0, 0⟩) :
    firstWordThrough L c (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J) ⟨0, 0, 0⟩ q =
      APFPaper6.TwoWaysGrid.zeroJ := by
  rw [firstWord_at_the_origin]
  have e1 : (fun p => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J p q)).1) =
      fun _ => ⟨0, 0, 0, 0⟩ := by
    funext p; simp [APFPaper6.TwoWaysGrid.onlyAtJ, hq, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  have e2 : (fun p => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J p q)).2) =
      fun _ => ⟨0, 0, 0, 0⟩ := by
    funext p; simp [APFPaper6.TwoWaysGrid.onlyAtJ, hq, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e1, e2, oneWordThrough_nought]
  rfl

theorem firstWord_at_the_origin_from_the_origin (c : Fin 4) (J : APFPaper6.TwoWays.Joint2) :
    firstWordThrough (APFOne.Quarter.witnessLinks 1) c (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J)
        ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ =
      APFPaper6.TwoWaysGrid.swapJ (oneAt c (APFPaper6.TwoWaysGrid.swapJ J).1,
        oneAt c (APFPaper6.TwoWaysGrid.swapJ J).2) := by
  rw [firstWord_at_the_origin, (APFOne.AtAPlace.column_of_onlyAtJ ⟨0, 0, 0⟩ J).1,
    (APFOne.AtAPlace.column_of_onlyAtJ ⟨0, 0, 0⟩ J).2, oneWordThrough_at_the_origin, oneWordThrough_at_the_origin]

theorem the_two_ways_words_at_the_origin (c d : Fin 4) (J : APFPaper6.TwoWays.Joint2) :
    secondWordThrough (APFOne.Quarter.witnessLinks 1) d (firstWordThrough (APFOne.Quarter.witnessLinks 1) c
        (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J)) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ =
      (oneAt d (APFPaper6.TwoWaysGrid.swapJ (oneAt c (APFPaper6.TwoWaysGrid.swapJ J).1,
          oneAt c (APFPaper6.TwoWaysGrid.swapJ J).2)).1,
        oneAt d (APFPaper6.TwoWaysGrid.swapJ (oneAt c (APFPaper6.TwoWaysGrid.swapJ J).1,
          oneAt c (APFPaper6.TwoWaysGrid.swapJ J).2)).2) := by
  rw [secondWord_at_the_origin]
  set Ψ' := firstWordThrough (APFOne.Quarter.witnessLinks 1) c
    (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J) with hΨ'
  have r1 : (fun q => (Ψ' ⟨0, 0, 0⟩ q).1) = onlyAt ⟨0, 0, 0⟩ (Ψ' ⟨0, 0, 0⟩ ⟨0, 0, 0⟩).1 := by
    funext q
    by_cases hq : q = ⟨0, 0, 0⟩
    · subst hq; simp [onlyAt]
    · rw [hΨ', firstWord_off_the_column _ c J q hq]; simp [onlyAt, hq, APFPaper6.TwoWaysGrid.zeroJ]
  have r2 : (fun q => (Ψ' ⟨0, 0, 0⟩ q).2) = onlyAt ⟨0, 0, 0⟩ (Ψ' ⟨0, 0, 0⟩ ⟨0, 0, 0⟩).2 := by
    funext q
    by_cases hq : q = ⟨0, 0, 0⟩
    · subst hq; simp [onlyAt]
    · rw [hΨ', firstWord_off_the_column _ c J q hq]; simp [onlyAt, hq, APFPaper6.TwoWaysGrid.zeroJ]
  rw [r1, r2, oneWordThrough_at_the_origin, oneWordThrough_at_the_origin, hΨ', firstWord_at_the_origin_from_the_origin]

theorem toC_swapJ (K : APFPaper6.TwoWays.Joint2) (i j : Fin 2) :
    toC (APFPaper6.TwoWaysGrid.swapJ K) (i, j) = toC K (j, i) := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := K
  fin_cases i <;> fin_cases j <;> rfl

theorem toC_second_of (f : Num4 → Num4) (A : Matrix (Fin 2) (Fin 2) ℂ) (hf : ∀ v, cpart (f v) = A *ᵥ cpart v)
    (K : APFPaper6.TwoWays.Joint2) : toC (f K.1, f K.2) = secondM A *ᵥ toC K := by
  funext ⟨i, j⟩
  fin_cases i
  · simp [toC, hf, secondM, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
  · simp [toC, hf, secondM, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

theorem toC_first_of (f : Num4 → Num4) (A : Matrix (Fin 2) (Fin 2) ℂ) (hf : ∀ v, cpart (f v) = A *ᵥ cpart v)
    (J : APFPaper6.TwoWays.Joint2) :
    toC (APFPaper6.TwoWaysGrid.swapJ (f (APFPaper6.TwoWaysGrid.swapJ J).1, f (APFPaper6.TwoWaysGrid.swapJ J).2)) =
      firstM A *ᵥ toC J := by
  funext ⟨i, j⟩
  rw [toC_swapJ]
  fin_cases j
  · show cpart (f (APFPaper6.TwoWaysGrid.swapJ J).1) i = _
    rw [hf]
    obtain ⟨⟨a, b, c, d⟩, ⟨e, g, h, k⟩⟩ := J
    fin_cases i <;>
      simp [toC, firstM, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, cpart,
        APFPaper6.TwoWaysGrid.swapJ]
  · show cpart (f (APFPaper6.TwoWaysGrid.swapJ J).2) i = _
    rw [hf]
    obtain ⟨⟨a, b, c, d⟩, ⟨e, g, h, k⟩⟩ := J
    fin_cases i <;>
      simp [toC, firstM, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, cpart,
        APFPaper6.TwoWaysGrid.swapJ]

theorem the_joints_record_weight_is_a_corner_after_the_two_words_matrices (c d : Fin 4) (J : APFPaper6.TwoWays.Joint2) :
    jointRecordWeight (APFOne.Quarter.witnessLinks 1) c d J = Complex.normSq (cornerVal (toC J) c d) := by
  unfold jointRecordWeight cornerVal
  rw [the_two_ways_words_at_the_origin, toC_second_of (oneAt d) (ctxMat d) (cpart_oneAt d),
    toC_first_of (oneAt c) (ctxMat c) (cpart_oneAt c), Matrix.mulVec_mulVec]

theorem one_way_products_from_the_four_weights (v w : Fin 2 → ℂ) (j l : Fin 2) :
    ∑ d : Fin 4, dualB d j l * ((starRingEnd ℂ) (∑ m, ctxMat d (ix (ctxSide d)) m * v m) *
      ∑ n, ctxMat d (ix (ctxSide d)) n * w n) = (starRingEnd ℂ) (v j) * w l := by
  fin_cases j <;> fin_cases l <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_two, dualB, ctxMat, ctxSide, ix, Fmat, Pmat, Complex.ext_iff]
  all_goals first | ring1 | (constructor <;> ring1)


theorem the_two_ways_matrices_together (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Ix) :
    (secondM B * firstM A) i j = A i.1 j.1 * B i.2 j.2 := by
  obtain ⟨i1, i2⟩ := i
  obtain ⟨j1, j2⟩ := j
  simp only [Matrix.mul_apply, secondM, firstM, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  ring

theorem cornerVal_eq (x : Ix → ℂ) (c d : Fin 4) :
    cornerVal x c d = ∑ i, ctxMat c (ix (ctxSide c)) i * ∑ j, ctxMat d (ix (ctxSide d)) j * x (i, j) := by
  unfold cornerVal
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [the_two_ways_matrices_together]
  ring

theorem products_from_the_sixteen_weights (x : Ix → ℂ) (a b : Ix) :
    (starRingEnd ℂ) (x a) * x b = ∑ c : Fin 4, ∑ d : Fin 4,
      dualB c a.1 b.1 * dualB d a.2 b.2 * (Complex.normSq (cornerVal x c d) : ℂ) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have step1 := one_way_products_from_the_four_weights (fun j => x (a1, j)) (fun j => x (b1, j)) a2 b2
  have step2 : ∀ d : Fin 4,
      (starRingEnd ℂ) (∑ m, ctxMat d (ix (ctxSide d)) m * x (a1, m)) * ∑ n, ctxMat d (ix (ctxSide d)) n * x (b1, n) =
        ∑ c : Fin 4, dualB c a1 b1 * ((starRingEnd ℂ) (cornerVal x c d) * cornerVal x c d) := by
    intro d
    rw [one_way_products_from_the_four_weights (fun i => ∑ j, ctxMat d (ix (ctxSide d)) j * x (i, j))
      (fun i => ∑ j, ctxMat d (ix (ctxSide d)) j * x (i, j)) a1 b1 |>.symm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [cornerVal_eq]
  show (starRingEnd ℂ) (x (a1, a2)) * x (b1, b2) = ∑ c : Fin 4, ∑ d : Fin 4,
      dualB c a1 b1 * dualB d a2 b2 * (Complex.normSq (cornerVal x c d) : ℂ)
  rw [← step1]
  simp_rw [step2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  ring


theorem complex_multiple_of_all_products (x x' : Ix → ℂ) (α : ℝ) (hα : 0 < α) (hx : x ≠ 0)
    (h : ∀ a b, (starRingEnd ℂ) (x' a) * x' b = (α : ℂ) * ((starRingEnd ℂ) (x a) * x b)) :
    ∃ κ : ℂ, x' = κ • x := by
  obtain ⟨a0, ha0⟩ : ∃ a0, x a0 ≠ 0 := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    exact hx (funext hc)
  have h0 : Complex.normSq (x' a0) = α * Complex.normSq (x a0) := by
    have e := h a0 a0
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self] at e
    exact_mod_cast e
  refine ⟨x' a0 / x a0, funext fun b => ?_⟩
  obtain ⟨κ, h1, h2⟩ := APFOne.Mirror.complex_multiple_of_products (x a0) (x b) (x' a0) (x' b) α hα (Or.inl ha0) h0
    (h a0 b)
  have hk : κ = x' a0 / x a0 := by
    rw [h1]; field_simp
  rw [Pi.smul_apply, smul_eq_mul, ← hk, h2]

theorem with_one_link_of_count_one_sixteen_record_weights_tell_joints_at_a_place_apart_exactly_up_to_a_complex_multiple
    (x x' : Ix → ℂ) (hx : x ≠ 0) (hx' : x' ≠ 0) :
    (∀ c d, Complex.normSq (cornerVal x c d) * ∑ a, Complex.normSq (x' a) =
      Complex.normSq (cornerVal x' c d) * ∑ a, Complex.normSq (x a)) ↔ ∃ κ : ℂ, x' = κ • x := by
  have pos : ∀ y : Ix → ℂ, y ≠ 0 → 0 < ∑ a, Complex.normSq (y a) := by
    intro y hy
    obtain ⟨a0, ha0⟩ : ∃ a0, y a0 ≠ 0 := by
      by_contra hc
      simp only [not_exists, ne_eq, not_not] at hc
      exact hy (funext hc)
    exact lt_of_lt_of_le (Complex.normSq_pos.2 ha0)
      (Finset.single_le_sum (fun a _ => Complex.normSq_nonneg (y a)) (Finset.mem_univ a0))
  have hN := pos x hx
  have hN' := pos x' hx'
  constructor
  · intro hw
    refine complex_multiple_of_all_products x x' ((∑ a, Complex.normSq (x' a)) / ∑ a, Complex.normSq (x a))
      (div_pos hN' hN) hx fun a b => ?_
    rw [products_from_the_sixteen_weights x a b, products_from_the_sixteen_weights x' a b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have e := hw c d
    have e' : (Complex.normSq (cornerVal x' c d) : ℂ) =
        (((∑ a, Complex.normSq (x' a)) / ∑ a, Complex.normSq (x a) : ℝ) : ℂ) * (Complex.normSq (cornerVal x c d) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
      linarith
    rw [e']
    ring
  · rintro ⟨κ, rfl⟩ c d
    have hc : ∀ c d, cornerVal (κ • x) c d = κ * cornerVal x c d := by
      intro c d
      unfold cornerVal
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [hc, Complex.normSq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum]
    ring

theorem the_four_no_word_contexts_add_to_the_joints_weight (J : APFPaper6.TwoWays.Joint2) :
    jointRecordWeight (APFOne.Quarter.witnessLinks 1) 0 0 J + jointRecordWeight (APFOne.Quarter.witnessLinks 1) 0 1 J +
        jointRecordWeight (APFOne.Quarter.witnessLinks 1) 1 0 J + jointRecordWeight (APFOne.Quarter.witnessLinks 1) 1 1 J =
      ∑ a, Complex.normSq (toC J a) := by
  simp only [the_joints_record_weight_is_a_corner_after_the_two_words_matrices, cornerVal_eq]
  simp [ctxMat, ctxSide, ix, Fin.sum_univ_two, Fintype.sum_prod_type, Matrix.one_apply]
  ring

theorem with_one_link_of_count_one_the_worlds_sixteen_record_weights_tell_held_joints_apart_exactly_up_to_a_complex_multiple
    (J J' : APFPaper6.TwoWays.Joint2) (hJ : toC J ≠ 0) (hJ' : toC J' ≠ 0) :
    (∀ c d, jointRecordWeight (APFOne.Quarter.witnessLinks 1) c d J *
        (jointRecordWeight (APFOne.Quarter.witnessLinks 1) 0 0 J' + jointRecordWeight (APFOne.Quarter.witnessLinks 1) 0 1 J' +
          jointRecordWeight (APFOne.Quarter.witnessLinks 1) 1 0 J' + jointRecordWeight (APFOne.Quarter.witnessLinks 1) 1 1 J') =
      jointRecordWeight (APFOne.Quarter.witnessLinks 1) c d J' *
        (jointRecordWeight (APFOne.Quarter.witnessLinks 1) 0 0 J + jointRecordWeight (APFOne.Quarter.witnessLinks 1) 0 1 J +
          jointRecordWeight (APFOne.Quarter.witnessLinks 1) 1 0 J + jointRecordWeight (APFOne.Quarter.witnessLinks 1) 1 1 J)) ↔
      ∃ κ : ℂ, toC J' = κ • toC J := by
  rw [the_four_no_word_contexts_add_to_the_joints_weight, the_four_no_word_contexts_add_to_the_joints_weight]
  simp only [the_joints_record_weight_is_a_corner_after_the_two_words_matrices]
  exact with_one_link_of_count_one_sixteen_record_weights_tell_joints_at_a_place_apart_exactly_up_to_a_complex_multiple
    (toC J) (toC J') hJ hJ'

theorem side_F_side_one : sideM true * Fmat * sideM false = (-2 + 2 * I) • single 0 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sideM, ix, Fmat, Matrix.mul_apply, single]

theorem side_F_side_ten : sideM false * Fmat * sideM true = (2 - 2 * I) • single 1 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sideM, ix, Fmat, Matrix.mul_apply, single]

theorem quarter_memL : quarterM ∈ Algebra.adjoin ℝ atAPlaceWithTheLink :=
  Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl rfl)))

theorem complex_smul_memL (c : ℂ) {M : Matrix Ix Ix ℂ} (hM : M ∈ Algebra.adjoin ℝ atAPlaceWithTheLink) :
    c • M ∈ Algebra.adjoin ℝ atAPlaceWithTheLink := by
  have e : c • M = c.re • M + c.im • (quarterM * M) := by
    ext i j
    simp [quarterM, Complex.ext_iff]
    ring
  rw [e]
  exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ hM _)
    (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ quarter_memL hM) _)

theorem firstF_memL : firstM Fmat ∈ Algebra.adjoin ℝ atAPlaceWithTheLink := by
  have e : firstM Fmat = makingM true true * firstM Fmat + makingM true false * firstM Fmat := by
    rw [← add_mul, a_ways_two_makings_add_to_the_identity true, one_mul]
  rw [e]
  exact Subalgebra.add_mem _ (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inl ⟨true, rfl⟩)))))
    (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, rfl⟩)))))

theorem secondF_memL : secondM Fmat ∈ Algebra.adjoin ℝ atAPlaceWithTheLink := by
  have e : secondM Fmat = makingM false true * secondM Fmat + makingM false false * secondM Fmat := by
    rw [← add_mul, a_ways_two_makings_add_to_the_identity false, one_mul]
  rw [e]
  exact Subalgebra.add_mem _ (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨true, rfl⟩))))))
    (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, rfl⟩))))))

theorem first_unit_memL (a c : Fin 2) : firstM (single a c 1) ∈ Algebra.adjoin ℝ atAPlaceWithTheLink := by
  have hP : ∀ s, firstM (sideM s) ∈ Algebra.adjoin ℝ atAPlaceWithTheLink :=
    fun s => Algebra.subset_adjoin (Or.inl ⟨true, s, rfl⟩)
  fin_cases a <;> fin_cases c
  · exact hP true
  · have e : firstM (single 0 1 1) =
        (-1 / 4 - I / 4) • (firstM (sideM true) * firstM Fmat * firstM (sideM false)) := by
      rw [← firstM_mul, ← firstM_mul, side_F_side_one, ← firstM_smul, smul_smul]
      congr 2
      ring_nf
      simp
      norm_num
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_memL _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP true) firstF_memL) (hP false))
  · have e : firstM (single 1 0 1) =
        (1 / 4 + I / 4) • (firstM (sideM false) * firstM Fmat * firstM (sideM true)) := by
      rw [← firstM_mul, ← firstM_mul, side_F_side_ten, ← firstM_smul, smul_smul]
      congr 2
      ring_nf
      simp
      norm_num
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_memL _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP false) firstF_memL) (hP true))
  · exact hP false

theorem second_unit_memL (b d : Fin 2) : secondM (single b d 1) ∈ Algebra.adjoin ℝ atAPlaceWithTheLink := by
  have hP : ∀ s, secondM (sideM s) ∈ Algebra.adjoin ℝ atAPlaceWithTheLink :=
    fun s => Algebra.subset_adjoin (Or.inl ⟨false, s, rfl⟩)
  fin_cases b <;> fin_cases d
  · exact hP true
  · have e : secondM (single 0 1 1) =
        (-1 / 4 - I / 4) • (secondM (sideM true) * secondM Fmat * secondM (sideM false)) := by
      rw [← secondM_mul, ← secondM_mul, side_F_side_one, ← secondM_smul, smul_smul]
      congr 2
      ring_nf
      simp
      norm_num
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_memL _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP true) secondF_memL) (hP false))
  · have e : secondM (single 1 0 1) =
        (1 / 4 + I / 4) • (secondM (sideM false) * secondM Fmat * secondM (sideM true)) := by
      rw [← secondM_mul, ← secondM_mul, side_F_side_ten, ← secondM_smul, smul_smul]
      congr 2
      ring_nf
      simp
      norm_num
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_memL _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP false) secondF_memL) (hP true))
  · exact hP false

theorem with_one_link_of_count_one_the_one_worlds_actions_at_a_place_generate_every_complex_map_of_the_joint :
    Algebra.adjoin ℝ atAPlaceWithTheLink = ⊤ := by
  refine eq_top_iff.2 fun M _ => ?_
  rw [Matrix.matrix_eq_sum_single M]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ => ?_
  rw [show single i j (M i j) = M i j • single i j (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one]]
  refine complex_smul_memL _ ?_
  rw [unit_eq]
  exact Subalgebra.mul_mem _ (first_unit_memL _ _) (second_unit_memL _ _)

theorem with_one_link_of_count_one_what_commutes_with_every_action_at_a_place_is_a_plus_b_times_the_quarter_turn
    (M : Matrix Ix Ix ℂ) (hM : ∀ N ∈ atAPlaceWithTheLink, Commute N M) :
    ∃ a b : ℝ, M = a • 1 + b • quarterM := by
  have hall : ∀ N ∈ Algebra.adjoin ℝ atAPlaceWithTheLink, Commute N M := by
    intro N hN
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hN (fun x hx => (hM x hx).symm)).symm
  refine what_commutes_with_every_fragment_is_a_complex_multiple_of_the_identity M (fun N _ => hall N ?_)
  rw [with_one_link_of_count_one_the_one_worlds_actions_at_a_place_generate_every_complex_map_of_the_joint]
  trivial

theorem a_quarter_of_the_partway_word_is_a_self_adjoint_idempotent :
    ((1 / 4 : ℂ) • Pmat)ᴴ = (1 / 4 : ℂ) • Pmat ∧ ((1 / 4 : ℂ) • Pmat) * ((1 / 4 : ℂ) • Pmat) = (1 / 4 : ℂ) • Pmat := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Pmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.ext_iff] <;> norm_num

theorem a_quarter_of_the_partway_word_does_not_commute_with_the_making :
    ¬ Commute ((1 / 4 : ℂ) • Pmat) (sideM true) := by
  intro h
  have := congrFun (congrFun h.eq 1) 0
  simp [Pmat, sideM, ix, Matrix.mul_apply, single, Complex.ext_iff] at this

theorem a_quarter_of_six_ticks_is_a_turn_of_the_two_parts :
    ((1 / 4 : ℂ) • Fmat)ᴴ * ((1 / 4 : ℂ) • Fmat) = 1 ∧ ¬ Commute Fmat (sideM true) := by
  refine ⟨?_, fun h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.ext_iff] <;> norm_num
  · have := congrFun (congrFun h.eq 1) 0
    simp [Fmat, sideM, ix, Matrix.mul_apply, single, Complex.ext_iff] at this

theorem the_partway_word_is_self_adjoint : Pmatᴴ = Pmat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pmat, Matrix.conjTranspose_apply]

theorem with_one_link_of_count_one_the_partway_word_acts_at_the_origin_by_Pmat (v : Num4) :
    cpart (APFOne.Mirror.partwayThrough (APFOne.Quarter.witnessLinks 1) (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) =
      Pmat *ᵥ cpart v := by
  rw [APFOne.Mirror.with_one_link_of_count_one_the_word_with_a_making_partway_acts_at_the_origin_by_fluxPartNum,
    cpart_fluxPartNum]

theorem with_one_link_of_count_one_six_ticks_act_at_the_origin_by_Fmat (v : Num4) :
    cpart (APFOne.Mirror.sixTicksThrough (APFOne.Quarter.witnessLinks 1) (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) =
      Fmat *ᵥ cpart v := by
  rw [APFOne.Mirror.with_one_link_of_count_one_six_ticks_act_at_the_origin_by_fluxNum, cpart_fluxNum]

theorem the_first_ways_quarter_partway_word_is_a_self_adjoint_idempotent_that_does_not_commute_with_its_making :
    (firstM ((1 / 4 : ℂ) • Pmat))ᴴ = firstM ((1 / 4 : ℂ) • Pmat) ∧
      firstM ((1 / 4 : ℂ) • Pmat) * firstM ((1 / 4 : ℂ) • Pmat) = firstM ((1 / 4 : ℂ) • Pmat) ∧
      ¬ Commute (firstM ((1 / 4 : ℂ) • Pmat)) (makingM true true) := by
  obtain ⟨hs, hi⟩ := a_quarter_of_the_partway_word_is_a_self_adjoint_idempotent
  refine ⟨by rw [firstM_conjTranspose, hs], by rw [← firstM_mul, hi], fun h => ?_⟩
  apply a_quarter_of_the_partway_word_does_not_commute_with_the_making
  have e := h.eq
  simp only [makingM] at e
  rw [← firstM_mul, ← firstM_mul] at e
  exact APFOne.AtAPlace.firstM_injective e

theorem with_one_link_of_count_one_k2s_clauses_4_6_7a_8_10_and_12_at_a_place_of_the_one_world :
    (Algebra.adjoin ℝ atAPlaceWithTheLink = ⊤ ∧
      ∀ M : Matrix Ix Ix ℂ, (∀ N ∈ atAPlaceWithTheLink, Commute N M) → ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
    ((∀ (M : Matrix Ix Ix ℂ) (u v : Ix → ℂ), wform (M *ᵥ u) v = wform u (Mᴴ *ᵥ v)) ∧
      Pmatᴴ = Pmat ∧ ((1 / 4 : ℂ) • Fmat)ᴴ * ((1 / 4 : ℂ) • Fmat) = 1 ∧ quarterMᴴ = quarterM ^ 3 ∧
      ∀ M ∈ Algebra.adjoin ℝ atAPlaceWithTheLink, Mᴴ ∈ Algebra.adjoin ℝ atAPlaceWithTheLink) ∧
    ((∀ v v' : Num4, weight v ≠ 0 → weight v' ≠ 0 →
        (∀ i, APFOne.Mirror.fourWeights v i * weight v' = APFOne.Mirror.fourWeights v' i * weight v) →
        ∃ κ : ℂ, cpart v' = κ • cpart v) ∧
      ∀ J J' : APFPaper6.TwoWays.Joint2, toC J ≠ 0 → toC J' ≠ 0 →
        ((∀ c d, jointRecordWeight (APFOne.Quarter.witnessLinks 1) c d J *
            (jointRecordWeight (APFOne.Quarter.witnessLinks 1) 0 0 J' +
              jointRecordWeight (APFOne.Quarter.witnessLinks 1) 0 1 J' +
              jointRecordWeight (APFOne.Quarter.witnessLinks 1) 1 0 J' +
              jointRecordWeight (APFOne.Quarter.witnessLinks 1) 1 1 J') =
          jointRecordWeight (APFOne.Quarter.witnessLinks 1) c d J' *
            (jointRecordWeight (APFOne.Quarter.witnessLinks 1) 0 0 J +
              jointRecordWeight (APFOne.Quarter.witnessLinks 1) 0 1 J +
              jointRecordWeight (APFOne.Quarter.witnessLinks 1) 1 0 J +
              jointRecordWeight (APFOne.Quarter.witnessLinks 1) 1 1 J)) ↔
          ∃ κ : ℂ, toC J' = κ • toC J)) ∧
    (∀ X : Matrix Ix Ix ℂ, (∀ J J' : APFPaper6.TwoWays.Joint2, wform (toC J') (X *ᵥ toC J) = 0) → X = 0) ∧
    ((∀ w s : Bool, (makingM w s)ᴴ = makingM w s ∧ makingM w s * makingM w s = makingM w s) ∧
      (∀ v : Num4, cpart (APFOne.Mirror.partwayThrough (APFOne.Quarter.witnessLinks 1) (onlyAt ⟨0, 0, 0⟩ v)
        ⟨0, 0, 0⟩) = Pmat *ᵥ cpart v) ∧
      ((firstM ((1 / 4 : ℂ) • Pmat))ᴴ = firstM ((1 / 4 : ℂ) • Pmat) ∧
        firstM ((1 / 4 : ℂ) • Pmat) * firstM ((1 / 4 : ℂ) • Pmat) = firstM ((1 / 4 : ℂ) • Pmat) ∧
        ¬ Commute (firstM ((1 / 4 : ℂ) • Pmat)) (makingM true true)) ∧
      ∀ M : Matrix Ix Ix ℂ, Mᴴ = M → M ∈ Algebra.adjoin ℝ atAPlaceWithTheLink) ∧
    (∀ J : APFPaper6.TwoWays.Joint2, APFPaper6.TwoWays.jweight J ≠ 0 → ∃ ω : Matrix Ix Ix ℂ →ₗ[ℝ] ℝ,
      ω 1 = 1 ∧ (∀ M : Matrix Ix Ix ℂ, 0 ≤ ω (Mᴴ * M)) ∧
      (∀ e : Matrix Ix Ix ℂ, IsEffectM e → 0 ≤ ω e ∧ ω e ≤ 1) ∧
      (∀ w s : Bool, ω (makingM w s) =
        (APFPaper6.TwoWays.jweight (APFPaper6.TwoWays.gained w s J) : ℝ) / (APFPaper6.TwoWays.jweight J : ℝ)) ∧
      ∀ M : Matrix Ix Ix ℂ, ω M = stateAt (toC J) M) := by
  have htop := with_one_link_of_count_one_the_one_worlds_actions_at_a_place_generate_every_complex_map_of_the_joint
  refine ⟨⟨htop, with_one_link_of_count_one_what_commutes_with_every_action_at_a_place_is_a_plus_b_times_the_quarter_turn⟩,
    ⟨the_adjoint_for_the_weight_form_is_the_conjugate_transpose, the_partway_word_is_self_adjoint,
      a_quarter_of_six_ticks_is_a_turn_of_the_two_parts.1, the_common_quarter_turns_adjoint_is_three_of_it,
      fun M _ => by rw [htop]; trivial⟩,
    ⟨APFOne.Mirror.with_one_link_of_count_one_four_record_weights_tell_numbers_apart_exactly_up_to_a_complex_multiple,
      with_one_link_of_count_one_the_worlds_sixteen_record_weights_tell_held_joints_apart_exactly_up_to_a_complex_multiple⟩,
    the_two_ended_score_separates_maps_of_the_joint,
    ⟨fun w s => ⟨a_making_is_its_own_adjoint w s, a_making_is_idempotent w s⟩,
      with_one_link_of_count_one_the_partway_word_acts_at_the_origin_by_Pmat,
      the_first_ways_quarter_partway_word_is_a_self_adjoint_idempotent_that_does_not_commute_with_its_making,
      fun M _ => by rw [htop]; trivial⟩,
    each_held_joint_gives_a_positive_unital_state⟩

end APFOne.WithTheLink

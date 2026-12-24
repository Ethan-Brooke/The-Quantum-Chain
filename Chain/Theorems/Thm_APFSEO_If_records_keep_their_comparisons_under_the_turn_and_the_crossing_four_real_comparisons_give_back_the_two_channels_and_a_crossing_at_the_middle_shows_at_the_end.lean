/-
name: APFSEO_If_records_keep_their_comparisons_under_the_turn_and_the_crossing_four_real_comparisons_give_back_the_two_channels_and_a_crossing_at_the_middle_shows_at_the_end
title: If records keep their comparisons under the turn and the crossing, four real comparisons give back the two channels, and a crossing at the middle shows at the end
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two APF rings carry a coherent half-flip?" (Closet apf-seo/mobius-two-rings-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. read_from_four_scores: the two complex channels from four real comparisons.
 2. record_interference: the two runs said in comparisons alone.
 3. disjoint_example: four separate records of equal weight are such.
note: An APF SEO side study. It asks for no change of count. The weights are squared sizes, and no chance is read from them. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheScoreOfTwoRawStatesOnATableOfRecords
import Theorems.Thm_APFSEO_Sixteen_comparisons_among_four_preparations_settle_whether_a_table_of_records_is_kept_by_the_second_rings_turn_and_by_the_crossing
import Theorems.Thm_APFSEO_For_holds_of_two_rings_one_test_of_four_bits_settles_whether_two_equal_steps_exchange_the_two_channels_and_no_hold_does_the_exchange_with_a_sign_in_two_equal_steps
import Definitions.Def_APFSEO_FourPreparationsAndTheirComparisons

set_option autoImplicit false

namespace TwoRingStudy

open APFPaper5.K1 APFSib.K1OnRecords APFSib.MobiusOccupant.ContextHoldReach

open MobiusStudy Complex

private theorem four_scores (G : Table) (c : ℝ)
    (eq : ∀ i j, G i j = if i = j then c else 0) (o : Raw) :
    score G same o = c * ((phases o 0).re + (phases o 1).re) ∧
    score G (cknock same) o = c * ((phases o 0).im + (phases o 1).im) ∧
    score G opposite o = c * ((phases o 0).re - (phases o 1).re) ∧
    score G (cknock opposite) o = c * ((phases o 0).im - (phases o 1).im) := by
  have e : G = (fun i j => if i = j then c else 0) := funext fun i => funext (eq i)
  rw [e]
  simp only [score,tableForm_diag,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool]
  simp [coords,outCoord,phases,ph,same,opposite,cknock,sub_eq_add_neg]

theorem read_from_four_scores {W : Type*} [Fintype W] (w : W → ℝ) (mark : Axis → W → Bool)
    (k : OnProbes (atomTable w mark) second) (d : OnProbes (atomTable w mark) invert)
    (nz : score (atomTable w mark) same same ≠ 0) (o : Raw) :
    fromScores (score (atomTable w mark)) o = readPair o := by
  obtain ⟨c,eq⟩ := (four_probes_iff w mark).mp ⟨k,d⟩
  obtain ⟨a,b,e,f⟩ := four_scores _ c eq o
  have denom : (score (atomTable w mark) same same : ℂ) ≠ 0 := by exact_mod_cast nz
  have val : score (atomTable w mark) same same = c * 2 := by
    rw [(four_scores _ c eq same).1]
    change c * ((1 : ℂ).re + (1 : ℂ).re) = c * 2
    norm_num
  apply Prod.ext
  · change (⟨_,_⟩ : ℂ) / _ = (phases o 0 + phases o 1) / 2
    apply (div_eq_iff denom).mpr
    rw [a,b,val]
    apply Complex.ext <;> simp <;> ring
  · change (⟨_,_⟩ : ℂ) / _ = (phases o 0 - phases o 1) / 2
    apply (div_eq_iff denom).mpr
    rw [e,f,val]
    apply Complex.ext <;> simp <;> ring

/-- The two runs expressed entirely through the real record comparisons.
    No midpoint weight, complex-linearity hypothesis, or endpoint readout
    equation occurs among the premises. -/
theorem record_interference {W : Type*} [Fintype W] (w : W → ℝ) (mark : Axis → W → Bool)
    (k : OnProbes (atomTable w mark) second) (d : OnProbes (atomTable w mark) invert)
    (nz : score (atomTable w mark) same same ≠ 0) :
    let read := fromScores (score (atomTable w mark))
    read same = ket0 ∧ read opposite = ket1 ∧
    Balanced (read (second same)) ∧ Balanced (read (invert (second same))) ∧
    read (second (second same)) = ket1 ∧
    read (second (invert (second same))) = (-I) • ket0 := by
  dsimp only
  simp only [read_from_four_scores w mark k d nz]
  have b := one_raw_test second_ok second_raw_test
  exact ⟨endpoints.1,endpoints.2,b.2.1,b.2.2.2.1,second_interferes.2⟩

/-- The score conditions can hold. Four equally weighted, disjoint records
    provide a mathematical witness, with no assertion of a physical process. -/
theorem disjoint_example :
    let G := atomTable (fun _ : Axis => (1/4 : ℝ)) (fun i a => decide (a = i))
    OnProbes G second ∧ OnProbes G invert ∧ score G same same ≠ 0 := by
  let w : Axis → ℝ := fun _ => 1/4
  let m : Axis → Axis → Bool := fun i a => decide (a = i)
  have diag : ∀ i j, atomTable w m i j = if i = j then 1/4 else 0 := by
    intro i j
    simp [atomTable,w,m,ind,mul_ite,Finset.sum_ite_eq']
    by_cases h : i = j
    · subst j
      rfl
    · rw [if_neg h,if_neg (Ne.symm h)]
  obtain ⟨k,d⟩ := (four_probes_iff w m).mpr ⟨1/4,diag⟩
  refine ⟨k,d,?_⟩
  change score (atomTable w m) same same ≠ 0
  rw [(four_scores _ _ diag same).1]
  change 1/4 * ((1 : ℂ).re + (1 : ℂ).re) ≠ 0
  norm_num

end TwoRingStudy

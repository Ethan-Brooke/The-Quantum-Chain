/-
name: APFSEO_Sixteen_comparisons_among_four_preparations_settle_whether_a_table_of_records_is_kept_by_the_second_rings_turn_and_by_the_crossing
title: Sixteen comparisons among four preparations settle whether a table of records is kept by the second rings turn and by the crossing
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two APF rings carry a coherent half-flip?" (Closet apf-seo/mobius-two-rings-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. probes_iff, four_probes_iff: two alike, two opposed, and each turned by the common knock.
 2. all_raw_iff: the same as asking it of every pair of raw states.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_FourPreparationsAndTheirComparisons
import Theorems.Thm_APFSEO_A_table_of_records_on_two_rings_is_kept_by_the_second_rings_turn_and_by_the_crossing_exactly_when_it_is_one_number_on_the_diagonal_and_nought_off_it
import Definitions.Def_APFSEO_TheTwoMovesOfTwoRingsOnTheirFourRealNumbers

set_option autoImplicit false

namespace TwoRingStudy

open APFPaper5.K1 APFSib.K1OnRecords APFSib.MobiusOccupant.ContextHoldReach

private theorem span_probes {P : Coeff → Prop}
    (close : ∀ (a b : ℝ) (x y : Coeff), P x → P y → P (a • x + b • y))
    (test : ∀ o, Probe o → P (coords o)) (x : Coeff) : P x := by
  let a := (x (0,false) + x (1,false)) / 2
  let b := (x (0,false) - x (1,false)) / 2
  let c := (x (0,true) + x (1,true)) / 2
  let d := (x (0,true) - x (1,true)) / 2
  have parts : x = (1 : ℝ) • (a • coords same + b • coords opposite) +
      (1 : ℝ) • (c • coords (cknock same) + d • coords (cknock opposite)) := by
    funext ⟨i,v⟩
    fin_cases i <;> cases v <;>
      simp [coords,outCoord,phases,ph,cknock,same,opposite,a,b,c,d] <;> ring
  rw [parts]
  exact close 1 1 _ _ (close a b _ _ (test same (by simp [Probe]))
    (test opposite (by simp [Probe]))) (close c d _ _
    (test (cknock same) (by simp [Probe])) (test (cknock opposite) (by simp [Probe])))

private theorem left_pair (G : Table) (a b : ℝ) (x y z : Coeff) :
    tableForm G (a • x + b • y) z = a * tableForm G x z + b * tableForm G y z := by
  simp only [tableForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem right_pair (G : Table) (a b : ℝ) (x y z : Coeff) :
    tableForm G z (a • x + b • y) = a * tableForm G z x + b * tableForm G z y := by
  simp only [tableForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem enough (G : Table) (F : Raw → Raw) (M : Coeff → Coeff)
    (lin : ∀ (a b : ℝ) (x y : Coeff), M (a • x + b • y) = a • M x + b • M y)
    (rep : ∀ o, coords (F o) = M (coords o)) :
    OnProbes G F ↔ Preserves G M := by
  constructor
  · intro h x y
    apply span_probes (P := fun v => tableForm G (M v) (M y) = tableForm G v y) _ _ x
    · intro a b u v hu hv
      rw [lin,left_pair,left_pair,hu,hv]
    · intro o ho
      apply span_probes (P := fun v =>
        tableForm G (M (coords o)) (M v) = tableForm G (coords o) v) _ _ y
      · intro a b u v hu hv
        rw [lin,right_pair,right_pair,hu,hv]
      · intro p hp
        rw [← rep, ← rep]
        exact h o p ho hp
  · intro h o p _ _
    rw [rep,rep,h]

theorem probes_iff (G : Table) :
    OnProbes G second ∧ OnProbes G invert ↔ Preserves G knockR ∧ Preserves G invertR := by
  apply and_congr
  · apply enough G second knockR _ knockR_actual
    intro a b x y
    funext i
    simp [knockR]
    split_ifs <;> ring
  · apply enough G invert invertR _ invertR_actual
    intro a b x y
    funext i
    simp [invertR]
    ring

/-- Only sixteen ordered tests for each move. These are tests of the
    real two-input record form, including cross terms between probes. -/
theorem four_probes_iff {W : Type*} [Fintype W] (w : W → ℝ) (mark : Axis → W → Bool) :
    OnProbes (atomTable w mark) second ∧ OnProbes (atomTable w mark) invert ↔
    ∃ c : ℝ, ∀ i j, atomTable w mark i j = if i = j then c else 0 :=
  (probes_iff _).trans (actual_record_table w mark)

theorem all_raw_iff {W : Type*} [Fintype W] (w : W → ℝ) (mark : Axis → W → Bool) :
    (∀ F : Raw → Raw, F = second ∨ F = invert → ∀ o p,
      recordForm w mark (phases (F o)) (phases (F p)) =
        recordForm w mark (phases o) (phases p)) ↔
    ∃ c : ℝ, ∀ i j, atomTable w mark i j = if i = j then c else 0 := by
  constructor
  · intro h
    apply (four_probes_iff w mark).mp
    exact ⟨fun o p _ _ => h second (.inl rfl) o p, fun o p _ _ => h invert (.inr rfl) o p⟩
  · intro h F hf o p
    obtain ⟨k,d⟩ := (actual_record_table w mark).mpr h
    unfold recordForm
    rcases hf with rfl | rfl
    · rw [knockR_actual,knockR_actual,k]
    · rw [invertR_actual,invertR_actual,d]

end TwoRingStudy

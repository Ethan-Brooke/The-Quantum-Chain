/-
APF Foundation Ledger — private research, Seeker 221
name: APFSeeker_four_whole_number_inputs_force_the_K5_maps_from_their_scalar_readings
title: Four scalar matches at four whole-number inputs force the original K5 maps
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 v2.31 and Supplement v7.33, rows 1588, 1660, 2273 and 2277, Builder 484.
statement: Four scalar matches at four whole-number inputs force the original K5 maps. The scope is the indicated typed action and observation family.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_only_matrix_meeting_the_relayed_readings_is_the_outer_product
import Theorems.Thm_APFSib_the_K5_end_restated_on_two_whole_gaussian_numbers_per_heading_so_the_turn_rules_four_part_number_is_not_reached

set_option autoImplicit false

namespace Seeker.Read221

open APFTwoG APFOne.Choi APFSib.KFiveTarget Matrix Complex
open APFSib.Place (relayM sideM)
open APFTwoG.Place (cpart)
open APFTwoG.MarkWorld (relay partOn)

open APFSib.TheKFiveStep

/-- The four witnesses in row 1660's spanning identity already have whole
Gaussian coordinates. We require equality only on those four settings. -/
theorem finiteUnique (f : NumG → NumG) {Φ Ψ : Op} (p : Fits f Φ) (q : Fits f Ψ) : Φ = Ψ := by
  have same (z : NumG) (h : z ∈ probes) :
      Φ (vecMulVec (cpart z) (star (cpart z))) = Ψ (vecMulVec (cpart z) (star (cpart z))) :=
    unique (p z h _ (realizes z)) (q z h _ (realizes z))
  have h0 := same ⟨1,0,0,0⟩ (by simp [probes])
  have v0 : cpart ⟨1,0,0,0⟩ = ![1,0] := by
    funext i
    fin_cases i <;> apply Complex.ext <;> simp [cpart]
  rw [v0] at h0
  have h1 := same ⟨0,0,1,0⟩ (by simp [probes])
  have v1 : cpart ⟨0,0,1,0⟩ = ![0,1] := by
    funext i
    fin_cases i <;> apply Complex.ext <;> simp [cpart]
  rw [v1] at h1
  have h2 := same ⟨1,0,1,0⟩ (by simp [probes])
  have v2 : cpart ⟨1,0,1,0⟩ = ![1,1] := by
    funext i
    fin_cases i <;> apply Complex.ext <;> simp [cpart]
  rw [v2] at h2
  have h3 := same ⟨1,0,0,1⟩ (by simp [probes])
  have v3 : cpart ⟨1,0,0,1⟩ = ![1,I] := by
    funext i
    fin_cases i <;> apply Complex.ext <;> simp [cpart]
  rw [v3] at h3
  obtain ⟨e00, e11, e01, e10⟩ := the_corners_from_four_rank_one_matrices
  have hs : ∀ i j : Fin 2, Φ (single i j 1) = Ψ (single i j 1) := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [e00, h0]
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
      rw [e01]
      simp only [map_add, map_sub, map_smul, h0, h1, h2, h3]
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
      rw [e10]
      simp only [map_sub, map_smul, h0, h1, h2, h3]
    · simp only [Fin.isValue, Fin.mk_one]
      rw [e11, h1]
  refine LinearMap.ext fun X => ?_
  rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hX : (single i j (X i j) : Matrix (Fin 2) (Fin 2) ℂ) = X i j • single i j 1 := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [hX, map_smul, map_smul, hs]


theorem fitBy (f : NumG → NumG) (Φ : Op)
    (h : ∀ z, Φ (vecMulVec (cpart z) (star (cpart z))) =
      vecMulVec (cpart (f z)) (star (cpart (f z)))) : Fits f Φ := by
  intro z _ X m
  rw [(forced X z).mp m, h]
  exact realizes _

theorem relayFit : Fits relay (conjL relayM) :=
  fitBy _ _ fun z =>
    (APFTwoG.TheKFiveStep.the_worlds_moves_of_a_way_on_its_rank_one_matrix z true).1

theorem knockFit : Fits turns (conjL (I • (1 : M))) :=
  fitBy _ _ fun z =>
    (APFTwoG.TheKFiveStep.the_worlds_moves_of_a_way_on_its_rank_one_matrix z true).2.2

theorem outcomeFit (s : Bool) : Fits (partOn s) (outcomes s) :=
  fitBy _ _ fun z =>
    (APFTwoG.TheKFiveStep.the_worlds_moves_of_a_way_on_its_rank_one_matrix z s).2.1

theorem exactMoves : moves = wayMoves := by
  ext Φ
  change (Fits relay Φ ∨ Fits turns Φ) ↔ Φ = conjL relayM ∨ Φ = conjL (I • (1 : M))
  constructor
  · exact Or.imp (fun p => finiteUnique _ p relayFit) (fun p => finiteUnique _ p knockFit)
  · rintro (rfl | rfl)
    · exact Or.inl relayFit
    · exact Or.inr knockFit

/-- No state matrix assignment in the hypothesis. The only specifications
of the candidate maps are four scalar matches at four numerical inputs.
The target itself remains the existing full matrix K5Target. -/
theorem fromNumbers :
    (∃! out : Bool → Op, ∀ s, Fits (partOn s) (out s)) ∧
    ∀ out : Bool → Op, (∀ s, Fits (partOn s) (out s)) → K5Target moves out := by
  have eq (out : Bool → Op) (h : ∀ s, Fits (partOn s) (out s)) : out = outcomes :=
    funext fun s => finiteUnique _ (h s) (outcomeFit s)
  refine ⟨⟨outcomes,outcomeFit,eq⟩,fun out h => ?_⟩
  rw [exactMoves, eq out h]
  exact the_supplied_moves_of_a_way_meet_the_K5_target

end Seeker.Read221

/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_K1_keeps_relations_iff_rearranged
title: A step on the records of a finite region keeps the relation between every two records exactly when it rearranges the distinctions and turns some of them over
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: ordinary mathematics on Def_APFPaper5_K1_AlignmentCount, Def_APFPaper5_K1_RegionSymmetries and
 Def_APFPaper5_K1_PairParity (holdStep). Paper 5 Supplement v7.33:1660-1680 (reversible ledger isometry:
 a represented coherent loop preserves the ledger form) is the statement this is the count-model reading of.
 It consumes no declared input of FOUNDATION_INPUTS.
consumes_inputs: none.
statement: (overlap_update) changing one distinction of the second record changes the overlap by the side of the
 first record there times the change of side. (one_apart_of_overlap) two records whose overlap is the number of
 distinctions less two differ on exactly one distinction. (side_inj) a side determines the value.
 (rearrangement_of_keeps_overlaps) a map of records that keeps every overlap is a rearrangement of the
 distinctions followed by turning some over. (keeps_overlaps_iff_rearranged) the two are equivalent.
reading: the hold sentence III ("a hold keeps the relation between any two records it moves") and the form
 "rearrange the distinctions, turn some over" are the same condition on a step. The second direction was
 proved before (holdStep_keeps_overlap); this file supplies the first for any finite number of distinctions.
not_claimed: that an admitted hold keeps overlaps; anything continuous; anything about states that are not
 records.
-/
import Theorems.Thm_APFPaper5_K1_list_reduced
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper5.K1

theorem overlap_update {D : Type*} [Fintype D] [DecidableEq D] (v w : D → Bool) (c : D) (b : Bool) :
    overlapOn Finset.univ v (Function.update w c b)
      = overlapOn Finset.univ v w + side (v c) * (side b - side (w c)) := by
  unfold overlapOn
  rw [← Finset.add_sum_erase Finset.univ (fun d => side (v d) * side (Function.update w c b d))
      (Finset.mem_univ c),
    ← Finset.add_sum_erase Finset.univ (fun d => side (v d) * side (w d)) (Finset.mem_univ c)]
  have h : ∑ d ∈ Finset.univ.erase c, side (v d) * side (Function.update w c b d)
      = ∑ d ∈ Finset.univ.erase c, side (v d) * side (w d) :=
    Finset.sum_congr rfl (fun d hd => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)])
  rw [h, Function.update_self]
  ring

theorem side_inj (a b : Bool) (h : side a = side b) : a = b := by
  cases a <;> cases b
  · rfl
  · exfalso
    unfold side at h
    norm_num at h
  · exfalso
    unfold side at h
    norm_num at h
  · rfl

theorem one_apart_of_overlap {D : Type*} [Fintype D] [DecidableEq D] (v w : D → Bool)
    (h : overlapOn Finset.univ v w = ((Finset.univ : Finset D).card : ℝ) - 2) :
    ∃ c : D, w = Function.update v c (!(v c)) := by
  have hne : v ≠ w := by
    intro hvw
    rw [hvw, overlap_of_same_alignment] at h
    linarith
  obtain ⟨c, hc⟩ : ∃ c : D, v c ≠ w c := by
    by_contra hno
    exact hne (funext fun d => by
      by_contra hd
      exact hno ⟨d, hd⟩)
  have hwc : w c = !(v c) := bool_ne_not (w c) (v c) (fun e => hc e.symm)
  have h2 := overlap_update v w c (v c)
  rw [h, hwc, side_not] at h2
  have e : side (v c) * (side (v c) - -side (v c)) = 2 * (side (v c) * side (v c)) := by ring
  rw [e, side_mul_self] at h2
  have h3 : overlapOn Finset.univ v (Function.update w c (v c))
      = ((Finset.univ : Finset D).card : ℝ) := by
    rw [h2]
    ring
  have h4 := eq_of_overlap_eq_card v (Function.update w c (v c)) h3
  refine ⟨c, funext fun d => ?_⟩
  by_cases hd : d = c
  · rw [hd, Function.update_self, hwc]
  · rw [Function.update_of_ne hd]
    have h5 := congrFun h4 d
    rw [Function.update_of_ne hd] at h5
    exact h5.symm

theorem rearrangement_of_keeps_overlaps {D : Type*} [Fintype D] [DecidableEq D]
    (g : (D → Bool) → D → Bool)
    (hiso : ∀ x y : D → Bool,
      overlapOn Finset.univ (g x) (g y) = overlapOn Finset.univ x y) :
    ∃ (sigma : D ≃ D) (f : D → Bool), ∀ v : D → Bool, g v = holdStep f sigma v := by
  obtain ⟨o, ho⟩ : ∃ o : D → Bool, ∀ d : D, o d = false := ⟨fun _ => false, fun _ => rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : (D → Bool) → D → Bool, ∀ v : D → Bool, g' v = rename (g o) (g v) :=
    ⟨_, fun _ => rfl⟩
  have hiso' : ∀ x y : D → Bool,
      overlapOn Finset.univ (g' x) (g' y) = overlapOn Finset.univ x y := by
    intro x y
    rw [hg' x, hg' y, overlap_rename, hiso]
  have hgo : g' o = o := by
    funext d
    rw [hg' o, ho d]
    show xor (g o d) (g o d) = false
    cases g o d <;> rfl
  have hinj : Function.Injective g' := step_injective_of_keeps_overlaps g' hiso'
  have hstep : ∀ (v : D → Bool) (d : D),
      overlapOn Finset.univ v (Function.update o d true) = overlapOn Finset.univ v o + 2 * side (v d) := by
    intro v d
    rw [overlap_update, ho d]
    unfold side
    norm_num
  have he : ∀ d : D, ∃ c : D, g' (Function.update o d true) = Function.update o c true := by
    intro d
    have h1 := hstep o d
    rw [overlap_of_same_alignment, ho d] at h1
    have h2 := hiso' o (Function.update o d true)
    rw [hgo, h1] at h2
    have h3 : overlapOn Finset.univ o (g' (Function.update o d true))
        = ((Finset.univ : Finset D).card : ℝ) - 2 := by
      rw [h2]
      unfold side
      norm_num
      ring
    obtain ⟨c, hc⟩ := one_apart_of_overlap o _ h3
    rw [ho c] at hc
    exact ⟨c, hc⟩
  choose tau htau using he
  have htau_inj : Function.Injective tau := by
    intro d d' hdd
    have h1 : g' (Function.update o d true) = g' (Function.update o d' true) := by
      rw [htau d, htau d', hdd]
    have h2 := congrFun (hinj h1) d
    rw [Function.update_self] at h2
    by_contra hne
    rw [Function.update_of_ne hne, ho d] at h2
    exact Bool.noConfusion h2
  have hval : ∀ (v : D → Bool) (d : D), g' v (tau d) = v d := by
    intro v d
    have a1 := hstep (g' v) (tau d)
    have a2 := hstep v d
    have a3 := hiso' v (Function.update o d true)
    have a4 := hiso' v o
    rw [htau d] at a3
    rw [hgo] at a4
    exact side_inj _ _ (by linarith)
  have hbij : Function.Bijective tau := ⟨htau_inj, Finite.injective_iff_surjective.mp htau_inj⟩
  have hback : ∀ c : D, tau ((Equiv.ofBijective tau hbij).symm c) = c :=
    fun c => (Equiv.ofBijective tau hbij).apply_symm_apply c
  refine ⟨(Equiv.ofBijective tau hbij).symm, g o, fun v => funext fun c => ?_⟩
  have h1 : g' v c = v ((Equiv.ofBijective tau hbij).symm c) := by
    have h2 := hval v ((Equiv.ofBijective tau hbij).symm c)
    rw [hback c] at h2
    exact h2
  show g v c = xor (g o c) (v ((Equiv.ofBijective tau hbij).symm c))
  rw [← h1, hg' v]
  show g v c = xor (g o c) (xor (g o c) (g v c))
  rw [bool_cancel]

theorem keeps_overlaps_iff_rearranged {D : Type*} [Fintype D] [DecidableEq D]
    (g : (D → Bool) → D → Bool) :
    (∀ x y : D → Bool, overlapOn Finset.univ (g x) (g y) = overlapOn Finset.univ x y) ↔
      ∃ (sigma : D ≃ D) (f : D → Bool), ∀ v : D → Bool, g v = holdStep f sigma v := by
  constructor
  · exact rearrangement_of_keeps_overlaps g
  · rintro ⟨sigma, f, hg⟩ x y
    rw [hg x, hg y, holdStep_keeps_overlap]

end APFPaper5.K1

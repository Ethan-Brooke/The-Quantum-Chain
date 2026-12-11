/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K1_hold_turns_one_over
title: Holds that reach every value of the relation include one that is not a rearrangement of the distinctions under any naming; turning distinctions over reaches every value, erases nothing, keeps every overlap, returns, and is a rearrangement of marks; the quarter turn then exists on two distinctions
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-13 18:39 HST ("Derive hold answer"). The continuity clause adopted
 2026-11-12 (Def_APFPaper5_K3_Continuity, TurnsReach: from every held state an admissible turn reaches every
 value of the range). The hold sentence adopted 2026-11-13 15:43 HST. The author's statements of 18:19 and
 18:21 HST. Thm_APFPaper5_K1_pair_parity. Thm_APFPaper5_K1_every_side_pattern.
consumes_inputs: none.
statement: (pairSign_and_oppositions) the sign of a pair is minus one to the number of oppositions.
 (reaching_every_value_needs_a_turn_over) if from every pair of records some admitted step reaches every
 number of oppositions, then some admitted step, at some record, does what no rearrangement of the
 distinctions does under any naming of the sides. (turning_over_reaches_every_value) reading distinctions the
 other way does reach every number of oppositions from every pair. (rename_rename, holdStep_injective,
 holdStep_keeps_overlap, holdStep_returns) a step made of rearranging and turning over sends different records
 to different records, keeps the overlap of any two records moved together, and with finitely many
 distinctions returns, a step being undone by repeating. (mem_marksOf_rearrange, mem_marksOf_rename,
 one_mark_of_each_distinction, mark_maps_keep_partners) both kinds of change move the marks a record holds by
 a map of marks that keeps the two marks of a distinction together. (turn_mixes_the_pair_of_step) any step
 that keeps overlaps and takes a record v0 to its opposite in two steps makes v0 and its next a pair with no
 overlap and moves a record's two numbers with that pair as a quarter turn. (quarter2_twice,
 two_distinctions_quarter_turn) exchanging two distinctions and turning the first over is such a step for
 every record. (quarter2_changes_sign, quarter2_is_not_a_rearrangement_in_any_naming,
 no_quarter_turn_by_rearranging_two) that step is not a rearrangement of the two distinctions under any
 naming, and no rearrangement of two distinctions is a quarter turn.
reading: read on counts, the adopted continuity clause needs a hold to be able to turn a single distinction
 over. The hold sentence is then read at the level of marks: turning a distinction over exchanges its two
 marks; no mark of the region is drawn or erased.
not_claimed: that the continuity clause as adopted (stated for a real interval) is met by any finite family;
 that a hold is admitted, or which holds are; that an interface is the two-component model; anything from the
 eight declared forms, which are not used.
-/
import Theorems.Thm_APFPaper5_K1_pair_parity
import Theorems.Thm_APFPaper5_K1_every_side_pattern
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace APFPaper5.K1

theorem pairSign_and_oppositions {D : Type*} (S : Finset D) (v w : D → Bool) :
    ∃ k : ℕ, pairSign S v w = (-1 : ℝ) ^ k ∧ opposeOn S v w = (k : ℝ) := by
  refine ⟨∑ d ∈ S, if v d = w d then 0 else 1, ?_, ?_⟩
  · unfold pairSign
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl (fun d _ => ?_)
    rw [side_mul_side]
    by_cases h : v d = w d
    · rw [if_pos h, if_pos h, pow_zero]
    · rw [if_neg h, if_neg h, pow_one]
  · unfold opposeOn
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    by_cases h : v d = w d
    · rw [if_pos h, if_pos h, Nat.cast_zero]
    · rw [if_neg h, if_neg h, Nat.cast_one]

theorem reaching_every_value_needs_a_turn_over {D : Type*} [Fintype D] [DecidableEq D]
    [Nonempty D] (Adm : Set ((D → Bool) → D → Bool))
    (hreach : ∀ (v w : D → Bool) (T : Finset D),
      ∃ g ∈ Adm, opposeOn Finset.univ v (g w) = (T.card : ℝ)) :
    ∃ g ∈ Adm, ∃ w : D → Bool, ∀ (f : D → Bool) (sigma : D ≃ D),
      rename f (rearrange sigma (rename f w)) ≠ g w := by
  obtain ⟨d0⟩ := ‹Nonempty D›
  obtain ⟨g, hg, h1⟩ := hreach (fun _ => true) (fun _ => true) {d0}
  refine ⟨g, hg, fun _ => true, fun f sigma => ?_⟩
  apply other_parity_not_reached_by_rearranging (fun _ => true) (fun _ => true)
  obtain ⟨k, hp, ho⟩ := pairSign_and_oppositions Finset.univ (fun _ : D => true) (g (fun _ => true))
  rw [ho, Finset.card_singleton] at h1
  have hk : k = 1 := by exact_mod_cast h1
  rw [hp, hk, pow_one, pairSign_same]

theorem turning_over_reaches_every_value {D : Type*} [Fintype D] [DecidableEq D]
    (v w : D → Bool) (T : Finset D) :
    ∃ f : D → Bool, opposeOn Finset.univ v (rename f w) = (T.card : ℝ) ∧
      overlapOn Finset.univ v (rename f w)
        = ((Finset.univ : Finset D).card : ℝ) - 2 * (T.card : ℝ) := by
  obtain ⟨w', h1, h2⟩ := every_number_of_oppositions_occurs Finset.univ T (Finset.subset_univ T) v
  obtain ⟨f, rfl⟩ := one_record_carried_to_any_other w w'
  exact ⟨f, h1, h2⟩

theorem bool_cancel (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

theorem rename_rename {D : Type*} (f v : D → Bool) : rename f (rename f v) = v :=
  funext (fun d => bool_cancel (f d) (v d))

theorem holdStep_injective {D : Type*} (f : D → Bool) (sigma : D ≃ D) :
    Function.Injective (holdStep f sigma) := by
  intro x y h
  have h2 := congrArg (rename f) h
  unfold holdStep at h2
  rw [rename_rename, rename_rename] at h2
  exact rearrange_injective sigma h2

theorem holdStep_keeps_overlap {D : Type*} [Fintype D] (f : D → Bool) (sigma : D ≃ D)
    (x y : D → Bool) :
    overlapOn Finset.univ (holdStep f sigma x) (holdStep f sigma y) = overlapOn Finset.univ x y := by
  unfold holdStep
  rw [overlap_rename, overlap_rearrange]

theorem holdStep_returns {D : Type*} [Finite D] (f : D → Bool) (sigma : D ≃ D) (v : D → Bool) :
    ∃ n : ℕ, 0 < n ∧ (holdStep f sigma)^[n] v = v ∧
      (holdStep f sigma)^[n - 1] (holdStep f sigma v) = v := by
  obtain ⟨k, n, hn, h⟩ := APFPaper5.K3.every_state_comes_to_return (holdStep f sigma) v
  have e : (holdStep f sigma)^[k] ((holdStep f sigma)^[n] v) = (holdStep f sigma)^[k] v := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
    exact h
  have hv : (holdStep f sigma)^[n] v = v := (holdStep_injective f sigma).iterate k e
  exact ⟨n, hn, hv, APFPaper5.K3.undo_is_a_repeat (holdStep f sigma) v n hn hv⟩

theorem mem_marksOf_rearrange {D : Type*} (sigma : D ≃ D) (v : D → Bool) (m : D × Bool) :
    m ∈ marksOf (rearrange sigma v) ↔ (sigma m.1, m.2) ∈ marksOf v := Iff.rfl

theorem mem_marksOf_rename {D : Type*} (f v : D → Bool) (m : D × Bool) :
    m ∈ marksOf (rename f v) ↔ (m.1, xor (f m.1) m.2) ∈ marksOf v := by
  obtain ⟨d, s⟩ := m
  show xor (f d) (v d) = s ↔ v d = xor (f d) s
  cases f d <;> cases v d <;> cases s <;> simp

theorem one_mark_of_each_distinction {D : Type*} (v : D → Bool) (d : D) (s : Bool) :
    (d, s) ∈ marksOf v ↔ s = v d := ⟨fun h => h.symm, fun h => h.symm⟩

theorem mark_maps_keep_partners (a s : Bool) : xor a (!s) = !(xor a s) := by
  cases a <;> cases s <;> rfl

theorem turn_mixes_the_pair_of_step {D : Type*} [Fintype D] (g : (D → Bool) → D → Bool)
    (hiso : ∀ x y : D → Bool,
      overlapOn Finset.univ (g x) (g y) = overlapOn Finset.univ x y)
    (v0 : D → Bool) (hhalf : g (g v0) = opposite v0) (x : D → Bool) :
    overlapOn Finset.univ (g x) v0 = - overlapOn Finset.univ x (g v0) ∧
      overlapOn Finset.univ (g x) (g v0) = overlapOn Finset.univ x v0 ∧
      overlapOn Finset.univ v0 (g v0) = 0 := by
  have e : opposite (g (g v0)) = v0 := by
    rw [hhalf]
    funext d
    unfold opposite
    rw [Bool.not_not]
  have key : ∀ y : D → Bool,
      overlapOn Finset.univ (g y) v0 = - overlapOn Finset.univ y (g v0) := by
    intro y
    calc overlapOn Finset.univ (g y) v0
        = overlapOn Finset.univ (g y) (opposite (g (g v0))) := by rw [e]
      _ = - overlapOn Finset.univ (g y) (g (g v0)) := overlap_opposite_right _ _ _
      _ = - overlapOn Finset.univ y (g v0) := by rw [hiso]
  refine ⟨key x, hiso x v0, ?_⟩
  have h := key v0
  have c := overlap_comm Finset.univ (g v0) v0
  linarith

theorem quarter2_twice (x : Fin 2 → Bool) : quarter2 (quarter2 x) = opposite x := by
  funext d
  have key : d = 0 ∨ d = 1 := by revert d; decide
  rcases key with rfl | rfl
  · show xor (firstOnly 0) (xor (firstOnly (swap2 0)) (x (swap2 (swap2 0)))) = !(x 0)
    have e1 : swap2 (swap2 (0 : Fin 2)) = 0 := by decide
    have e2 : firstOnly (swap2 0) = false := by decide
    have e3 : firstOnly 0 = true := by decide
    rw [e1, e2, e3]
    cases x 0 <;> rfl
  · show xor (firstOnly 1) (xor (firstOnly (swap2 1)) (x (swap2 (swap2 1)))) = !(x 1)
    have e1 : swap2 (swap2 (1 : Fin 2)) = 1 := by decide
    have e2 : firstOnly (swap2 1) = true := by decide
    have e3 : firstOnly 1 = false := by decide
    rw [e1, e2, e3]
    cases x 1 <;> rfl

theorem two_distinctions_quarter_turn (v0 x : Fin 2 → Bool) :
    overlapOn Finset.univ (quarter2 x) v0 = - overlapOn Finset.univ x (quarter2 v0) ∧
      overlapOn Finset.univ (quarter2 x) (quarter2 v0) = overlapOn Finset.univ x v0 ∧
      overlapOn Finset.univ v0 (quarter2 v0) = 0 :=
  turn_mixes_the_pair_of_step quarter2
    (fun x y => holdStep_keeps_overlap firstOnly swap2 x y) v0 (quarter2_twice v0) x

theorem quarter2_changes_sign (v w : Fin 2 → Bool) :
    pairSign Finset.univ v (quarter2 w) = - pairSign Finset.univ v w := by
  unfold quarter2 holdStep
  rw [pairSign_rename_one, pairSign_rearrange_one]
  have c : (∏ d : Fin 2, side (!(firstOnly d))) = -1 := by
    rw [Fin.prod_univ_two]
    have a : firstOnly 0 = true := by decide
    have b : firstOnly 1 = false := by decide
    rw [a, b]
    simp [side]
  rw [c]
  ring

theorem quarter2_is_not_a_rearrangement_in_any_naming (w f : Fin 2 → Bool)
    (sigma : Fin 2 ≃ Fin 2) : rename f (rearrange sigma (rename f w)) ≠ quarter2 w :=
  other_parity_not_reached_by_rearranging w w (quarter2 w) (quarter2_changes_sign w w) f sigma

theorem no_quarter_turn_by_rearranging_two (sigma : Fin 2 ≃ Fin 2) (v0 : Fin 2 → Bool) :
    ¬ ∀ d : Fin 2, v0 (sigma (sigma d)) = !(v0 d) := by
  intro h
  have key : sigma (sigma 0) = 0 := by
    by_contra hne
    have h1 : sigma 0 ≠ 0 := fun e => hne (by rw [e, e])
    have h2 : sigma (sigma 0) ≠ sigma 0 := fun e => h1 (sigma.injective e)
    have a := (sigma 0).isLt
    have b := (sigma (sigma 0)).isLt
    have h1' : (sigma 0).val ≠ 0 := fun e => h1 (Fin.ext e)
    have hne' : (sigma (sigma 0)).val ≠ 0 := fun e => hne (Fin.ext e)
    have h2' : (sigma (sigma 0)).val ≠ (sigma 0).val := fun e => h2 (Fin.ext e)
    omega
  have h0 := h 0
  rw [key] at h0
  cases hv : v0 0 <;> rw [hv] at h0 <;> exact absurd h0 (by decide)

end APFPaper5.K1

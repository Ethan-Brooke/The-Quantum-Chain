/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_every_programs_paths_keep_the_whole_of_every_vector_and_the_round_has_the_bringings_paths_each_followed_by_the_trys_with_the_shares_of_its_kinds_from_theirs
title: Every program's paths keep the whole of every vector; and the round has the bringing's paths, each followed
 by the try's, with the shares of its kinds from theirs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 08:30 Pacific: "Proceed", to this seat's line "Next I join the helper brought and the
 try into one round, with its paths' kinds and shares."; 08:44: "Return to the previous work and continue". This
 seat's leaves_sum_oneM and jsem4_complete (the resource world), sum_done (row 208's file), rows 223, 226 and 227
 (mass, mass_univ, wt_sum_one, paths_bind, mass_bind, flat2_all, mem_flatM, msum_le, wt_nonneg), this pass's Def.
status: PROVED, for all instruments and every rule of meeting. It asks nothing of any world.
statement: in words. Number 3 is the helper.
 1. (squares_of_a_forms_paths_sum_to_one, paths_total, mass_le_all, paths_mass_le) The maps of a form's paths on
    the sixteen corners have squares summing to one. So the paths of any program keep the whole of every vector:
    their weights add up to the vector's weight; and the weight on the paths of any one kind is at most that.
 2. (every_path_of_the_helper_brought_is_on_the_helper_alone) If every path of the walk leaves every number but the
    helper where it was and has a map on the helper alone, so does every path of the helper brought.
 3. (round_paths, mem_roundM) The round has the paths roundM; each is a path of the second program after a good
    path of the first, or the path told nothing done after a path of the first not told good.
 4. (round_mass, round_share_ge) The weight on the round's paths of one kind is the sum over the first program's
    paths. If the first's good paths keep at least c of a vector and end where the second's paths of a kind keep at
    least g of every vector, the round's paths of that kind keep at least g c of it.
 5. (round_share_le) If the kind does not hold of the tag told where nothing is done, and from every end the
    second's paths of the kind keep at most t of every vector, the round's paths of the kind keep at most t of it.
note: Item 1 types what this seat's NOTE of 08:25 said was not typed: that the kinds' weights add up. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheRoundTheHelperBroughtThenWhereItIsToldGoodTheTryAndElsewhereNothingDoneWithItsPaths
import Theorems.Thm_APFSib_the_helper_brought_has_the_paths_its_steps_build_a_good_path_is_the_runs_map_after_the_success_and_the_reading_on_the_helper_alone_and_the_good_paths_keep_a_share_of_every_vector
import Theorems.Thm_APFSib_a_path_ending_where_a_program_never_sets_its_continuation_has_the_zero_map_a_forms_paths_have_squares_summing_to_one_and_programs_told_phases_bind_with_their_weights

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry
  APFSib.OneTryThm APFSib.TryPaths APFSib.TryPathsThm APFSib.BridgeThm APFSib.FlatHelper APFSib.FlatHelperThm
  APFSib.Round

namespace APFSib.RoundThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}

/-! ## 1. The paths keep the whole -/

/-- The maps of a form's paths on the sixteen corners have squares summing to one. -/
theorem squares_of_a_forms_paths_sum_to_one {T : Type} (P : HProg sem meets T) (s : Fin 4 → S) (ι : Type)
    [Fintype ι] (tag : ι → T) (endS : ι → Fin 4 → S) (K : ι → Matrix W4 W4 ℂ)
    (h : WFormAt P s ι tag endS K) : ∑ p, (K p)ᴴ * K p = 1 := by
  have E := h.1 (fun _ s' => TreeM.done s') (Matrix W4 W4 ℂ) (fun M => Mᴴ * M)
  rw [APFSib.ResWorldThm.leaves_sum_oneM (fun s a => APFSib.ResWorldThm.jsem4_complete sem meets s a)
    (P (fun _ s' => TreeM.done s') s)] at E
  rw [E]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [APFSib.ProgThm.sum_done (sem := sem) (meets := meets) (endS p) (fun M => (M * K p)ᴴ * (M * K p)),
    Matrix.one_mul]

/-- **The paths of any program keep the whole of every vector.** -/
theorem paths_total {T : Type} (P : HProg sem meets T) (s : Fin 4 → S)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (h : HasPaths P s m) (ψ : W4 → ℂ) :
    mass (fun _ : T => true) ψ m = wt ψ := by
  obtain ⟨ι, inst, tag, endS, K, hW, rfl⟩ := h
  rw [mass_univ]
  simp only [if_true]
  exact wt_sum_one K (squares_of_a_forms_paths_sum_to_one P s ι tag endS K hW) ψ

/-- The weight on the paths of one kind is at most the weight on them all. -/
theorem mass_le_all {T : Type} (sel : T → Bool) (ψ : W4 → ℂ)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) : mass sel ψ m ≤ mass (fun _ : T => true) ψ m := by
  refine msum_le m (fun x => if sel x.1 = true then wt (x.2.2 *ᵥ ψ) else 0)
    (fun x => if (fun _ : T => true) x.1 = true then wt (x.2.2 *ᵥ ψ) else 0) (fun x _ => ?_)
  show (if sel x.1 = true then wt (x.2.2 *ᵥ ψ) else 0) ≤ (if true = true then wt (x.2.2 *ᵥ ψ) else 0)
  rw [if_pos rfl]
  split_ifs
  · exact le_refl _
  · exact wt_nonneg _

theorem paths_mass_le {T : Type} (P : HProg sem meets T) (s : Fin 4 → S)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (h : HasPaths P s m) (sel : T → Bool) (ψ : W4 → ℂ) :
    mass sel ψ m ≤ wt ψ :=
  (mass_le_all sel ψ m).trans (le_of_eq (paths_total P s m h ψ))

/-! ## 2. The helper brought, all its paths -/

/-- If every path of the walk leaves every number but the helper where it was and has a map on the helper alone,
so does every path of the helper brought. -/
theorem every_path_of_the_helper_brought_is_on_the_helper_alone (sem : ∀ s, A s → Inst S) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) (s : Fin 4 → S)
    (mW : Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (hW : ∀ w ∈ mW, (∀ i, i ≠ 3 → w.2.1 i = s i) ∧ ∃ kw : M2', w.2.2 = onWay4 3 kw) :
    ∀ x ∈ bringM sem q r isSucc js1 mW, (∀ i, i ≠ 3 → x.2.1 i = s i) ∧ ∃ X : M2', x.2.2 = onWay4 3 X := by
  intro x hx
  unfold bringM at hx
  obtain ⟨w, hw, hxw⟩ := Multiset.mem_bind.mp hx
  obtain ⟨hOth, kw, hkw⟩ := hW w hw
  by_cases htp : w.1 = true
  · rw [if_pos htp] at hxw
    obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.mp hxw
    obtain ⟨k, y, hy, rfl⟩ := mem_flatM sem _ _ _ _ w.2.1 y' hy'
    obtain ⟨hO, X, hX, -⟩ := flat2_all sem q isSucc js1 _ y hy
    refine ⟨fun i hi => ?_, X * (sem (w.2.1 3) (r (w.2.1 3))).K k * kw, ?_⟩
    · show y.2.1 i = s i
      rw [hO i hi, Function.update_of_ne hi]
      exact hOth i hi
    · show y.2.2 * onWay4 3 ((sem (w.2.1 3) (r (w.2.1 3))).K k) * w.2.2 = _
      rw [hX, hkw, APFSib.LabelTreeThm.onWay4_mul, APFSib.LabelTreeThm.onWay4_mul]
  · rw [if_neg htp, Multiset.map_singleton, Multiset.mem_singleton] at hxw
    subst hxw
    refine ⟨fun i hi => hOth i hi, kw, ?_⟩
    show (1 : Matrix W4 W4 ℂ) * w.2.2 = _
    rw [Matrix.one_mul, hkw]

/-! ## 3. The round -/

theorem round_paths (B : HProg sem meets Bool) (Tr : HProg sem meets TryTag) (s : Fin 4 → S)
    (mB : Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ)) (hB : HasPaths B s mB)
    (mT : (Fin 4 → S) → Multiset (TryTag × (Fin 4 → S) × Matrix W4 W4 ℂ)) (hT : ∀ e, HasPaths Tr e (mT e)) :
    HasPaths (roundP B Tr) s (roundM mB mT) := by
  refine paths_bind B _ s mB hB (fun t e => if t = true then mT e else {(TryTag.none, e, 1)}) (fun t e => ?_)
  cases t
  · exact paths_ret TryTag.none e
  · exact hT e

/-- Each path of the round is a path of the second program after a good path of the first, or the path told
nothing done after a path of the first not told good. -/
theorem mem_roundM (mB : Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (mT : (Fin 4 → S) → Multiset (TryTag × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (x : TryTag × (Fin 4 → S) × Matrix W4 W4 ℂ) (hx : x ∈ roundM mB mT) :
    ∃ w ∈ mB, (w.1 = true ∧ ∃ y ∈ mT w.2.1, x = after w.2.2 y) ∨
      (¬ w.1 = true ∧ x = after w.2.2 (TryTag.none, w.2.1, 1)) := by
  unfold roundM at hx
  obtain ⟨w, hw, hxw⟩ := Multiset.mem_bind.mp hx
  refine ⟨w, hw, ?_⟩
  by_cases htp : w.1 = true
  · rw [if_pos htp] at hxw
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hxw
    exact Or.inl ⟨htp, y, hy, rfl⟩
  · rw [if_neg htp, Multiset.map_singleton, Multiset.mem_singleton] at hxw
    exact Or.inr ⟨htp, hxw⟩

theorem round_mass (sel : TryTag → Bool) (ψ : W4 → ℂ) (mB : Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (mT : (Fin 4 → S) → Multiset (TryTag × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    mass sel ψ (roundM mB mT) = (mB.map fun x => mass sel (x.2.2 *ᵥ ψ)
      (if x.1 = true then mT x.2.1 else {(TryTag.none, x.2.1, 1)})).sum :=
  mass_bind sel ψ mB (fun t e => if t = true then mT e else {(TryTag.none, e, 1)})

/-- **The round's share of a kind, from below.** -/
theorem round_share_ge (sel : TryTag → Bool) (mB : Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (mT : (Fin 4 → S) → Multiset (TryTag × (Fin 4 → S) × Matrix W4 W4 ℂ)) (c g : ℝ) (hg : 0 ≤ g)
    (Q : (Fin 4 → S) → Prop) (hQ : ∀ x ∈ mB, x.1 = true → Q x.2.1)
    (hT : ∀ e, Q e → ∀ ψ : W4 → ℂ, g * wt ψ ≤ mass sel ψ (mT e)) (ψ : W4 → ℂ)
    (hB : c * wt ψ ≤ mass (fun t : Bool => t) ψ mB) : g * c * wt ψ ≤ mass sel ψ (roundM mB mT) := by
  rw [round_mass]
  calc g * c * wt ψ = g * (c * wt ψ) := by ring
    _ ≤ g * mass (fun t : Bool => t) ψ mB := mul_le_mul_of_nonneg_left hB hg
    _ = (mB.map fun x => g * (if x.1 = true then wt (x.2.2 *ᵥ ψ) else 0)).sum := by
        rw [Multiset.sum_map_mul_left]
        rfl
    _ ≤ _ := msum_le mB _ _ (fun x hx => by
        by_cases hx1 : x.1 = true
        · simp only [if_pos hx1]
          exact hT _ (hQ x hx hx1) _
        · simp only [if_neg hx1, mul_zero]
          exact mass_nonneg _ _ _)

/-- **The round's share of a kind, from above.** -/
theorem round_share_le (sel : TryTag → Bool) (hnone : sel TryTag.none = false)
    (mB : Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (mT : (Fin 4 → S) → Multiset (TryTag × (Fin 4 → S) × Matrix W4 W4 ℂ)) (t : ℝ) (ht : 0 ≤ t)
    (hT : ∀ (e : Fin 4 → S) (ψ : W4 → ℂ), mass sel ψ (mT e) ≤ t * wt ψ) (ψ : W4 → ℂ)
    (hB : mass (fun _ : Bool => true) ψ mB = wt ψ) : mass sel ψ (roundM mB mT) ≤ t * wt ψ := by
  rw [round_mass]
  calc (mB.map fun x => mass sel (x.2.2 *ᵥ ψ)
        (if x.1 = true then mT x.2.1 else {(TryTag.none, x.2.1, 1)})).sum
      ≤ (mB.map fun x => t * (if (fun _ : Bool => true) x.1 = true then wt (x.2.2 *ᵥ ψ) else 0)).sum :=
        msum_le mB _ _ (fun x _ => by
          simp only [if_true]
          by_cases hx1 : x.1 = true
          · simp only [if_pos hx1]
            exact hT _ _
          · simp only [if_neg hx1, mass_single, hnone]
            exact mul_nonneg ht (wt_nonneg _))
    _ = t * mass (fun _ : Bool => true) ψ mB := by
        rw [Multiset.sum_map_mul_left]
        rfl
    _ = t * wt ψ := by rw [hB]

end APFSib.RoundThm

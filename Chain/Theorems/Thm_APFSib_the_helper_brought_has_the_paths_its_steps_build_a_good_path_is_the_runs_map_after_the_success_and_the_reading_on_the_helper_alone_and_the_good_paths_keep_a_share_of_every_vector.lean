/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_the_helper_brought_has_the_paths_its_steps_build_a_good_path_is_the_runs_map_after_the_success_and_the_reading_on_the_helper_alone_and_the_good_paths_keep_a_share_of_every_vector
title: The helper brought has the paths its steps build; a good path is the run's map after the success and the
 reading, on the helper alone; and the good paths keep a share of every vector
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 07:44 Pacific: "Proceed". Rows 221 and 223 (paths_act, follow_paths, read_paths,
 follow_all, all_step, follow_mass, mass_after, mass_sum, mass_single, wt_scal, wt_sum_one, inst_sum); this pass's
 bridge (paths_bind, mass_bind).
status: PROVED, for all instruments and every rule of meeting. It asks nothing of any world.
statement: in words. Number 3 is the helper.
 1. (flat2_paths, flat_paths, bring_paths) flat2P, flatP and bringP have the paths flat2M, flatM and bringM.
 2. (follow_single_all, flat2_all, mem_flatM) Every path of flat2M leaves every number but the helper where it
    was, and its map is a map on the helper alone. If it is told good, that map is the run's map after the branch
    map of a branch isSucc picks out, and the helper ends where the run ends. Every path of flatM is a path of
    flat2M after a branch of the reading.
 3. (wt_nonneg, msum_le, mass_nonneg) Weights are not below nought.
 4. (flat2_mass_ge) If a branch isSucc picks out is followed by a run that can be followed, and the run's map
    after that branch's map has square g times one, the good paths of flat2M keep at least g of every vector.
 5. (flat_mass_ge) If after every branch of the reading the good paths of flat2M keep at least c of every vector,
    so do the good paths of flatM.
 6. (bring_mass_ge) If the walk's good paths keep at least η of a vector and end where the good paths of flatM
    keep at least c of every vector, the good paths of the helper brought keep at least c η of that vector.
note: Nothing here says the good path's map is a column with entries of one size beside a row; that is the one
 world's. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheFlatHelperAReadingAQuarterWordAndOnASuccessARunToldGoodAtItsEndAndTheHelperBroughtAWalkThenTheFlatHelperWithTheirPaths
import Theorems.Thm_APFSib_a_form_on_the_helpers_corners_is_a_form_on_the_sixteen_with_its_paths_and_its_weight_and_one_program_then_another_has_the_firsts_paths_each_followed_by_the_seconds

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry
  APFSib.OneTryThm APFSib.TryPaths APFSib.TryPathsThm APFSib.BridgeThm APFSib.FlatHelper

namespace APFSib.FlatHelperThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

variable {S : Type} {A : S → Type}

/-! ## 1. Paths -/

theorem flat2_paths (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (q : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) (s : Fin 4 → S) :
    HasPaths (flat2P sem meets q isSucc js1) s (flat2M sem q isSucc js1 s) := by
  refine paths_act 3 (fun s => q (s 3)) _ s
    (fun j => if isSucc (s 3) j = true then
        followM sem q (fun _ s'' => {(true, s'', 1)}) (fun _ s'' => {(false, s'', 1)})
          (js1 (Function.update s 3 ((sem (s 3) (q (s 3))).next j))) 1
          (Function.update s 3 ((sem (s 3) (q (s 3))).next j))
      else {(false, Function.update s 3 ((sem (s 3) (q (s 3))).next j), 1)}) (fun j => ?_)
  by_cases hs : isSucc (s 3) j = true
  · simp only [if_pos hs]
    exact paths_congr _ (followP q (fun _ => hret true) (fun _ => hret false)
      (js1 (Function.update s 3 ((sem (s 3) (q (s 3))).next j))) 1) _ _ (fun _ => rfl)
      (follow_paths q _ _ _ _ (fun _ s => paths_ret true s) (fun _ s => paths_ret false s) _ 1 _)
  · simp only [if_neg hs]
    exact paths_ret false _

theorem flat_paths (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) (s : Fin 4 → S) :
    HasPaths (flatP sem meets q r isSucc js1) s (flatM sem q r isSucc js1 s) :=
  read_paths r _ _ (fun _ _ s => flat2_paths sem meets q isSucc js1 s) 1 s

theorem bring_paths (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (W : (Fin 4 → S) → HProg sem meets Bool)
    (q r : ∀ x : S, A x) (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ)
    (s : Fin 4 → S) (mW : Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ)) (hW : HasPaths (W s) s mW) :
    HasPaths (bringP sem meets W q r isSucc js1) s (bringM sem q r isSucc js1 mW) := by
  refine paths_congr _ (hbind (W s) (fun ok => if ok = true then flatP sem meets q r isSucc js1 else hret false))
    s _ (fun _ => rfl) ?_
  refine paths_bind (W s) _ s mW hW
    (fun t e => if t = true then flatM sem q r isSucc js1 e else {(false, e, 1)}) (fun t e => ?_)
  cases t
  · exact paths_ret false e
  · exact flat_paths sem meets q r isSucc js1 e

/-! ## 2. What the paths are -/

/-- A run followed and told good at its end: every path's map is on the helper alone; a good path's is the run's
map, and it ends where the run ends. -/
theorem follow_single_all (sem : ∀ s, A s → Inst S) (q : ∀ x : S, A x) (js : List ℕ) (s : Fin 4 → S) :
    ∀ x ∈ followM sem q (fun _ s'' => {(true, s'', 1)}) (fun _ s'' => {(false, s'', 1)}) js 1 s,
      (∀ i, i ≠ 3 → x.2.1 i = s i) ∧ ∃ X : M2', x.2.2 = onWay4 3 X ∧
        (x.1 = true → X = runMap sem q (s 3) js ∧ x.2.1 3 = runEnd sem q (s 3) js) := by
  have hI : ∀ (s' : Fin 4 → S) (x : S), (∀ i, i ≠ 3 → s' i = s i) →
      ∀ i, i ≠ 3 → Function.update s' 3 x i = s i := fun s' x hs' i hi => by
    rw [Function.update_of_ne hi]
    exact hs' i hi
  have key := follow_all (sem := sem) (T := Bool) q (fun _ s'' => {(true, s'', 1)})
    (fun _ s'' => {(false, s'', 1)})
    (fun G y => (∀ i, i ≠ 3 → y.2.1 i = s i) ∧ ∃ Z : M2', y.2.2 = onWay4 3 Z ∧
      (y.1 = true → Z * G = runMap sem q (s 3) js ∧ y.2.1 3 = runEnd sem q (s 3) js))
    (fun G X y hy => by
      obtain ⟨h1, Z, hZ, h2⟩ := hy
      refine ⟨h1, Z * X, ?_, fun ht => ?_⟩
      · show y.2.2 * onWay4 3 X = onWay4 3 (Z * X)
        rw [hZ, APFSib.LabelTreeThm.onWay4_mul]
      · obtain ⟨a, b⟩ := h2 ht
        exact ⟨by rw [Matrix.mul_assoc]; exact a, b⟩)
    (fun s' => ∀ i, i ≠ 3 → s' i = s i) hI
    (fun G s' hs' y hy => by
      rw [Multiset.mem_singleton] at hy
      subst hy
      exact ⟨hs', 1, (APFSib.OneTryThm.onWay4_one 3).symm, fun h => Bool.noConfusion h⟩)
    js 1 s (fun _ _ => rfl)
    (fun G' s' hs' hG' he' y hy => by
      rw [Multiset.mem_singleton] at hy
      subst hy
      exact ⟨hs', 1, (APFSib.OneTryThm.onWay4_one 3).symm,
        fun _ => ⟨by rw [Matrix.one_mul, hG', Matrix.mul_one], he'⟩⟩)
  intro x hx
  obtain ⟨h1, Z, hZ, h2⟩ := key x hx
  exact ⟨h1, Z, hZ, fun ht => by
    obtain ⟨a, b⟩ := h2 ht
    exact ⟨by rw [← a, Matrix.mul_one], b⟩⟩

/-- Every path of `flat2M` leaves every number but the helper where it was, and its map is on the helper alone; a
good path's is the run's map after the branch map of a branch `isSucc` picks out, and it ends where the run ends. -/
theorem flat2_all (sem : ∀ s, A s → Inst S) (q : ∀ x : S, A x) (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool)
    (js1 : (Fin 4 → S) → List ℕ) (s : Fin 4 → S) :
    ∀ x ∈ flat2M sem q isSucc js1 s, (∀ i, i ≠ 3 → x.2.1 i = s i) ∧ ∃ X : M2', x.2.2 = onWay4 3 X ∧
      (x.1 = true → ∃ j : Fin (sem (s 3) (q (s 3))).n, isSucc (s 3) j = true ∧
        X = runMap sem q ((sem (s 3) (q (s 3))).next j)
            (js1 (Function.update s 3 ((sem (s 3) (q (s 3))).next j))) * (sem (s 3) (q (s 3))).K j ∧
        x.2.1 3 = runEnd sem q ((sem (s 3) (q (s 3))).next j)
          (js1 (Function.update s 3 ((sem (s 3) (q (s 3))).next j)))) := by
  unfold flat2M
  refine all_step _ _ _ (fun j y hy => ?_)
  by_cases hs : isSucc (s 3) j = true
  · rw [if_pos hs] at hy
    obtain ⟨h1, Z, hZ, h2⟩ := follow_single_all sem q _ _ y hy
    refine ⟨fun i hi => (h1 i hi).trans (Function.update_of_ne hi _ _), Z * (sem (s 3) (q (s 3))).K j, ?_,
      fun ht => ?_⟩
    · show y.2.2 * onWay4 3 ((sem (s 3) (q (s 3))).K j) = _
      rw [hZ, APFSib.LabelTreeThm.onWay4_mul]
    · obtain ⟨a, b⟩ := h2 ht
      rw [Function.update_self] at a b
      exact ⟨j, hs, by rw [a], b⟩
  · rw [if_neg hs, Multiset.mem_singleton] at hy
    subst hy
    refine ⟨fun i hi => Function.update_of_ne hi _ _, (sem (s 3) (q (s 3))).K j, ?_,
      fun h => Bool.noConfusion h⟩
    show (1 : Matrix W4 W4 ℂ) * onWay4 3 ((sem (s 3) (q (s 3))).K j) = _
    rw [Matrix.one_mul]

/-- Every path of `flatM` is a path of `flat2M` after a branch of the reading. -/
theorem mem_flatM (sem : ∀ s, A s → Inst S) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) (s : Fin 4 → S)
    (x : Bool × (Fin 4 → S) × Matrix W4 W4 ℂ) (hx : x ∈ flatM sem q r isSucc js1 s) :
    ∃ (k : Fin (sem (s 3) (r (s 3))).n),
      ∃ y ∈ flat2M sem q isSucc js1 (Function.update s 3 ((sem (s 3) (r (s 3))).next k)),
        x = after (onWay4 3 ((sem (s 3) (r (s 3))).K k)) y := by
  unfold flatM readM at hx
  obtain ⟨k, -, hk⟩ := Multiset.mem_sum.mp hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hk
  exact ⟨k, y, hy, rfl⟩

/-! ## 3. Weights -/

theorem wt_nonneg (ψ : W4 → ℂ) : 0 ≤ wt ψ := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem msum_le {α : Type} (m : Multiset α) (f g : α → ℝ) (h : ∀ x ∈ m, f x ≤ g x) :
    (m.map f).sum ≤ (m.map g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (h a (Multiset.mem_cons_self a s)) (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem mass_nonneg {T : Type} (sel : T → Bool) (ψ : W4 → ℂ)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) : 0 ≤ mass sel ψ m := by
  have h := msum_le m (fun _ => (0 : ℝ)) (fun x => if sel x.1 = true then wt (x.2.2 *ᵥ ψ) else 0)
    (fun x _ => by
      split_ifs
      · exact wt_nonneg _
      · exact le_refl 0)
  simpa [mass] using h

/-- The good paths of `flat2M` keep at least `g` of every vector. -/
theorem flat2_mass_ge (sem : ∀ s, A s → Inst S) (q : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) (s : Fin 4 → S) (ψ : W4 → ℂ)
    (j0 : Fin (sem (s 3) (q (s 3))).n) (hs : isSucc (s 3) j0 = true)
    (hrun : RunOK sem q ((Function.update s 3 ((sem (s 3) (q (s 3))).next j0)) 3)
      (js1 (Function.update s 3 ((sem (s 3) (q (s 3))).next j0))))
    (g : ℝ)
    (hg : (runMap sem q ((Function.update s 3 ((sem (s 3) (q (s 3))).next j0)) 3)
          (js1 (Function.update s 3 ((sem (s 3) (q (s 3))).next j0))) * (sem (s 3) (q (s 3))).K j0)ᴴ *
        (runMap sem q ((Function.update s 3 ((sem (s 3) (q (s 3))).next j0)) 3)
          (js1 (Function.update s 3 ((sem (s 3) (q (s 3))).next j0))) * (sem (s 3) (q (s 3))).K j0) =
        ((g : ℝ) : ℂ) • (1 : M2')) :
    g * wt ψ ≤ mass (fun t : Bool => t) ψ (flat2M sem q isSucc js1 s) := by
  unfold flat2M
  rw [mass_sum]
  simp only [mass_after]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => mass_nonneg _ _ _) (Finset.mem_univ j0))
  simp only [if_pos hs]
  rw [follow_mass (fun t : Bool => t) q _ _ (fun G s ψ => by simp [mass_single]) _ 1 _ _ hrun]
  simp only [mass_single, ↓reduceIte, Matrix.mulVec_mulVec, APFSib.LabelTreeThm.onWay4_mul]
  exact (wt_scal _ g (by
    rw [APFSib.LabelTreeThm.onWay4_ct, APFSib.LabelTreeThm.onWay4_mul, hg, APFSib.OneHelperThm.onWay4_smul,
      APFSib.OneTryThm.onWay4_one]) ψ).symm

/-- If after every branch of the reading the good paths of `flat2M` keep at least `c` of every vector, so do the
good paths of `flatM`. -/
theorem flat_mass_ge (sem : ∀ s, A s → Inst S) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) (s : Fin 4 → S) (c : ℝ)
    (h : ∀ (k : Fin (sem (s 3) (r (s 3))).n) (ψ : W4 → ℂ), c * wt ψ ≤
      mass (fun t : Bool => t) ψ (flat2M sem q isSucc js1 (Function.update s 3 ((sem (s 3) (r (s 3))).next k))))
    (ψ : W4 → ℂ) : c * wt ψ ≤ mass (fun t : Bool => t) ψ (flatM sem q r isSucc js1 s) := by
  unfold flatM readM
  rw [mass_sum]
  simp only [mass_after]
  calc c * wt ψ = ∑ k, c * wt (onWay4 3 ((sem (s 3) (r (s 3))).K k) *ᵥ ψ) := by
        rw [← Finset.mul_sum, wt_sum_one _ (inst_sum _ _) ψ]
    _ ≤ _ := Finset.sum_le_sum (fun k _ => h k _)

/-- The good paths of the helper brought keep at least `c η` of the vector. -/
theorem bring_mass_ge (sem : ∀ s, A s → Inst S) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ)
    (mW : Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ)) (η c : ℝ) (hc : 0 ≤ c) (P : (Fin 4 → S) → Prop)
    (hP : ∀ x ∈ mW, x.1 = true → P x.2.1)
    (hflat : ∀ e, P e → ∀ ψ : W4 → ℂ, c * wt ψ ≤ mass (fun t : Bool => t) ψ (flatM sem q r isSucc js1 e))
    (ψ : W4 → ℂ) (hη : η * wt ψ ≤ mass (fun t : Bool => t) ψ mW) :
    c * η * wt ψ ≤ mass (fun t : Bool => t) ψ (bringM sem q r isSucc js1 mW) := by
  unfold bringM
  rw [mass_bind (fun t : Bool => t) ψ mW
    (fun t e => if t = true then flatM sem q r isSucc js1 e else {(false, e, 1)})]
  calc c * η * wt ψ = c * (η * wt ψ) := by ring
    _ ≤ c * mass (fun t : Bool => t) ψ mW := mul_le_mul_of_nonneg_left hη hc
    _ = (mW.map fun x => c * (if x.1 = true then wt (x.2.2 *ᵥ ψ) else 0)).sum := by
        rw [Multiset.sum_map_mul_left]
        rfl
    _ ≤ _ := msum_le mW _ _ (fun x hx => by
        by_cases hx1 : x.1 = true
        · simp only [if_pos hx1]
          exact hflat _ (hP x hx hx1) _
        · simp only [if_neg hx1, mul_zero]
          exact mass_nonneg _ _ _)

end APFSib.FlatHelperThm

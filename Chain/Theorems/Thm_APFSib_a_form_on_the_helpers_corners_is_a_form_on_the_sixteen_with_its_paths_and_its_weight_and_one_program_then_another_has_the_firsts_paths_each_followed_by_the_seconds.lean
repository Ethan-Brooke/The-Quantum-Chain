/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_a_form_on_the_helpers_corners_is_a_form_on_the_sixteen_with_its_paths_and_its_weight_and_one_program_then_another_has_the_firsts_paths_each_followed_by_the_seconds
title: A form on the helpers' corners is a form on the sixteen, with its paths and its weight; and one program
 then another has the first's paths, each followed by the second's
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 07:44 Pacific: "Proceed", to this seat's line "Next I type the bridge, then the
 helper brought flat to u." Row 203's forms (PFormAt, form_bind); rows 221 and 223 (WFormAt, HasPaths, after,
 mass, wt, mass_after); row 187's startWeight.
status: PROVED, for all instruments and every rule of meeting. It asks nothing of any world.
statement: in words.
 1. (sums_agree) Two finite families whose sums agree under every map into the four-by-four matrices have sums
    that agree under every map into any commutative monoid: they are one list with repeats.
 2. (wform_of_pform, paths_of_pform) So a form of row 203, with maps K p on the helpers' corners, is a form of
    row 221 with the maps 1 ⊗ K p on the sixteen corners; and the program has those paths.
 3. (wt_split, kron_one_mulVec, wt_kron, weight_of_pform, mass_univ) A vector's weight on the sixteen corners is
    the sum over the carriers' corners of its parts' weights on the helpers'; so a weight that a form's good
    paths keep of every start on the helpers' corners, they keep of every vector on the sixteen.
 4. (wform_bind, paths_bind, mass_bind) One program then another has for its paths the first's, each followed by
    the second's from where it ends; and the weight on its paths of one kind is the sum, over the first's paths,
    of the weight of the vector after that path's map on the second's paths of that kind.
note: Item 2 is what lets the builder's walk home (row 222), typed on the helpers' corners, be set before the try
 (row 221), typed on all sixteen. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_trys_paths_are_the_list_its_own_steps_build_each_is_told_its_map_and_the_weight_on_the_paths_with_both_meetings_is_the_weight_after_the_runs_map

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.ResRetry
  APFSib.OneTry APFSib.OneTryThm APFSib.TryPaths APFSib.TryPathsThm

namespace APFSib.BridgeThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}

/-- Two finite families whose sums agree under every map into the four-by-four matrices have sums that agree under
every map into any commutative monoid. -/
theorem sums_agree {α ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → α) (b : κ → α)
    (h : ∀ Φ : α → M4, ∑ i, Φ (a i) = ∑ j, Φ (b j)) (M : Type) [AddCommMonoid M] (Ψ : α → M) :
    ∑ i, Ψ (a i) = ∑ j, Ψ (b j) := by
  classical
  have hm : (Finset.univ : Finset ι).val.map a = (Finset.univ : Finset κ).val.map b := by
    refine Multiset.ext.mpr (fun x => ?_)
    have h1 := congrFun (congrFun (h fun y => if x = y then (1 : M4) else 0) (0, 0)) (0, 0)
    have e : ∀ y : α, (if x = y then (1 : M4) else 0) (0, 0) (0, 0) = if x = y then (1 : ℂ) else 0 := fun y => by
      split_ifs <;> simp
    simp only [Matrix.sum_apply, e, Finset.sum_boole] at h1
    have h2 : (Finset.univ.filter fun i => x = a i).card = (Finset.univ.filter fun j => x = b j).card :=
      Nat.cast_injective h1
    rw [Multiset.count_map, Multiset.count_map]
    exact h2
  calc ∑ i, Ψ (a i) = ((Finset.univ.val.map a).map Ψ).sum := by
        rw [Multiset.map_map]
        rfl
    _ = ((Finset.univ.val.map b).map Ψ).sum := by rw [hm]
    _ = ∑ j, Ψ (b j) := by
        rw [Multiset.map_map]
        rfl

/-- A form on the helpers' corners is a form on the sixteen corners. -/
theorem wform_of_pform {T : Type} (P : HProg sem meets T) (s : Fin 4 → S) (ι : Type) [Fintype ι] (tag : ι → T)
    (endS : ι → Fin 4 → S) (K : ι → M4) (h : PFormAt P s ι tag endS K) :
    WFormAt P s ι tag endS (fun p => APFTarget.kron (1 : M4) (K p)) := by
  refine ⟨fun k M _ Φ => ?_, h.2⟩
  have key := sums_agree (leafKM (P k s))
    (fun x : Σ p, Fin (leafNM (k (tag p) (endS p))) =>
      leafKM (k (tag x.1) (endS x.1)) x.2 * APFTarget.kron (1 : M4) (K x.1))
    (fun Φ' => (h.1 k Φ').trans (Fintype.sum_sigma (fun x : Σ p, Fin (leafNM (k (tag p) (endS p))) =>
      Φ' (leafKM (k (tag x.1) (endS x.1)) x.2 * APFTarget.kron (1 : M4) (K x.1)))).symm) M Φ
  exact key.trans (Fintype.sum_sigma _)

/-- So the program has those paths. -/
theorem paths_of_pform {T : Type} (P : HProg sem meets T) (s : Fin 4 → S) (ι : Type) [Fintype ι] (tag : ι → T)
    (endS : ι → Fin 4 → S) (K : ι → M4) (h : PFormAt P s ι tag endS K) :
    HasPaths P s (Finset.univ.val.map fun p => (tag p, endS p, APFTarget.kron (1 : M4) (K p))) :=
  ⟨ι, inferInstance, tag, endS, _, wform_of_pform P s ι tag endS K h, rfl⟩

/-- A vector's weight on the sixteen corners is the sum over the carriers' corners of its parts' weights. -/
theorem wt_split (ψ : W4 → ℂ) : wt ψ = ∑ c : Fin 2 × Fin 2, startWeight (fun h => ψ (c, h)) := by
  rw [wt, Fintype.sum_prod_type]
  rfl

theorem kron_one_mulVec (K : M4) (ψ : W4 → ℂ) (c h : Fin 2 × Fin 2) :
    (APFTarget.kron (1 : M4) K *ᵥ ψ) (c, h) = (K *ᵥ fun h' => ψ (c, h')) h := by
  show ∑ w : W4, APFTarget.kron (1 : M4) K (c, h) w * ψ w = ∑ h', K h h' * ψ (c, h')
  rw [Fintype.sum_prod_type]
  simp only [APFTarget.kron, Matrix.one_apply]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc
    simp [Ne.symm hc]
  · simp

theorem wt_kron (K : M4) (ψ : W4 → ℂ) :
    wt (APFTarget.kron (1 : M4) K *ᵥ ψ) = ∑ c : Fin 2 × Fin 2, startWeight (K *ᵥ fun h => ψ (c, h)) := by
  rw [wt_split]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  congr 1
  funext h
  exact kron_one_mulVec K ψ c h

/-- A weight that a form's good paths keep of every start on the helpers' corners, they keep of every vector on
the sixteen. -/
theorem weight_of_pform {ι : Type} [Fintype ι] (tag : ι → Bool) (K : ι → M4) (η : ℝ)
    (h : ∀ v : Fin 2 × Fin 2 → ℂ, η * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0)
    (ψ : W4 → ℂ) :
    η * wt ψ ≤ ∑ p, if tag p = true then wt (APFTarget.kron (1 : M4) (K p) *ᵥ ψ) else 0 := by
  rw [wt_split, Finset.mul_sum]
  calc ∑ c : Fin 2 × Fin 2, η * startWeight (fun h => ψ (c, h))
      ≤ ∑ c : Fin 2 × Fin 2, ∑ p, if tag p = true then startWeight (K p *ᵥ fun h => ψ (c, h)) else 0 :=
        Finset.sum_le_sum (fun c _ => h _)
    _ = ∑ p, if tag p = true then wt (APFTarget.kron (1 : M4) (K p) *ᵥ ψ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        split_ifs
        · rw [wt_kron]
        · simp

/-- The weight on a form's paths of one kind, as a sum over the paths. -/
theorem mass_univ {T : Type} {ι : Type} [Fintype ι] (sel : T → Bool) (ψ : W4 → ℂ) (tag : ι → T)
    (endS : ι → Fin 4 → S) (K : ι → Matrix W4 W4 ℂ) :
    mass sel ψ (Finset.univ.val.map fun p => (tag p, endS p, K p)) =
      ∑ p, if sel (tag p) = true then wt (K p *ᵥ ψ) else 0 := by
  simp only [mass, Multiset.map_map]
  rfl

/-- One program then another, on the sixteen corners. -/
theorem wform_bind {T T' : Type} (P : HProg sem meets T) (Q : T → HProg sem meets T') (s : Fin 4 → S)
    (ι : Type) [Fintype ι] (tag : ι → T) (endS : ι → Fin 4 → S) (K : ι → Matrix W4 W4 ℂ)
    (hP : WFormAt P s ι tag endS K)
    (κ : ι → Type) [∀ p, Fintype (κ p)] (tag' : ∀ p, κ p → T') (endS' : ∀ p, κ p → Fin 4 → S)
    (K' : ∀ p, κ p → Matrix W4 W4 ℂ)
    (hQ : ∀ p, WFormAt (Q (tag p)) (endS p) (κ p) (tag' p) (endS' p) (K' p)) :
    WFormAt (hbind P Q) s (Σ p, κ p) (fun x => tag' x.1 x.2) (fun x => endS' x.1 x.2)
      (fun x => K' x.1 x.2 * K x.1) := by
  refine ⟨fun k M _ Φ => ?_, fun k l => ?_⟩
  · show ∑ l, Φ (leafKM (P (fun t s' => Q t k s') s) l) = _
    rw [hP.1 (fun t s' => Q t k s') M Φ, Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [(hQ p).1 k M (fun L => Φ (L * K p))]
    refine Finset.sum_congr rfl (fun p' _ => Finset.sum_congr rfl (fun l' _ => ?_))
    rw [Matrix.mul_assoc]
  · obtain ⟨p, l1, e1, f1⟩ := hP.2 (fun t s' => Q t k s') l
    obtain ⟨p', l2, e2, f2⟩ := (hQ p).2 k l1
    refine ⟨⟨p, p'⟩, l2, ?_, f1.trans f2⟩
    show leafKM (P (fun t s' => Q t k s') s) l = _
    rw [e1, e2, Matrix.mul_assoc]

/-- **One program then another** has the first's paths, each followed by the second's from where it ends. -/
theorem paths_bind {T T' : Type} (P : HProg sem meets T) (Q : T → HProg sem meets T') (s : Fin 4 → S)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (hP : HasPaths P s m)
    (mQ : T → (Fin 4 → S) → Multiset (T' × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (hQ : ∀ t e, HasPaths (Q t) e (mQ t e)) :
    HasPaths (hbind P Q) s (m.bind fun x => (mQ x.1 x.2.1).map (after x.2.2)) := by
  obtain ⟨ι, inst, tag, endS, K, hW, rfl⟩ := hP
  choose κ instκ tag' endS' K' hW' hm' using fun p : ι => hQ (tag p) (endS p)
  refine ⟨Σ p, κ p, inferInstance, fun x => tag' x.1 x.2, fun x => endS' x.1 x.2,
    fun x => K' x.1 x.2 * K x.1, wform_bind P Q s ι tag endS K hW κ tag' endS' K' hW', ?_⟩
  have e1 : (Finset.univ : Finset (Σ p, κ p)).val =
      (Finset.univ : Finset ι).val.bind (fun p => (Finset.univ : Finset (κ p)).val.map (Sigma.mk p)) := rfl
  rw [e1, Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr (fun p _ => ?_)
  rw [Multiset.map_map, ← hm' p, Multiset.map_map]
  rfl

/-- The weight on the paths of one kind of one program then another. -/
theorem mass_bind {T T' : Type} (sel : T' → Bool) (ψ : W4 → ℂ)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (mQ : T → (Fin 4 → S) → Multiset (T' × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    mass sel ψ (m.bind fun x => (mQ x.1 x.2.1).map (after x.2.2)) =
      (m.map fun x => mass sel (x.2.2 *ᵥ ψ) (mQ x.1 x.2.1)).sum := by
  rw [mass, Multiset.map_bind, Multiset.sum_bind]
  refine congrArg Multiset.sum (Multiset.map_congr rfl (fun x _ => ?_))
  exact mass_after sel ψ x.2.2 (mQ x.1 x.2.1)

end APFSib.BridgeThm

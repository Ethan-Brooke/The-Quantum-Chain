/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_a_labelled_trees_effect_on_the_joint_is_its_full_effect_between_the_helpers_start_a_graft_sums_the_follow_ons_over_the_first_trees_leaves_and_a_yes_no_tree_runs_on_one_number
title: A labelled tree's effect on the joint is its full effect between the helpers' start; a graft sums the
 follow-ons' full effects over the first tree's leaves; and a yes/no tree of one number's instruments runs on one
 number of the four with a labelled tree set at its yes leaves and another at its no leaves
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 20:08 Pacific: "Proceed". This seat's plan of 11:09, item 3. Row 185 (onWay4_zero to
 onWay4_three, kron_mulG, kron_ctG, readOut_kron, readOut_sum); row 213 (sum_step); row 196 (onWay4_id, APFSib.NearCorrThm); this
 seat's Def of labelled process trees.
status: PROVED, for any instruments and any rule of meeting.
statement: in words.
 1. (lsum_step, fullEff_leaves) The full effect of a label is the sum, over the leaves with that label, of the leaf
    map's adjoint times the leaf map.
 2. (fullEff_graft) The full effect of a tree with labelled trees set at its ends is the sum over the tree's leaves
    of the leaf map's adjoint, the full effect of the tree set at that leaf's end, and the leaf map.
 3. (kron_read, label_sum) On the four numbers, the sum over the leaves with a label and the helpers' last corners
    of each carriers' map's adjoint times itself is the full effect between the helpers' start.
 4. (joint_effect_of_a_labelled_tree, held_joint_effect_of_a_labelled_tree, fullEff_heldL) So the joint fragment's
    effect matrix of a labelled tree, read at a label, is helpersInᴴ · fullEff · helpersIn, with meetings read and
    with meetings held or read; and a read world's labelled tree has the same full effect in the held world.
 5. (graft_carriers) Where every tree set at an end has a full effect of the form D ⊗ 1, carriers beside helpers,
    the graft's effect on the carriers is the sum over the first tree's carriers' maps C of Cᴴ D C, with D that of
    the leaf's end.
 6. (onWay4_mul, onWay4_ct, onWay4_sum, onWay4_sub, onWay4_nought) A map on one number of the four is
    multiplicative, keeps adjoints, and is additive.
 7. (a_yes_no_tree_on_one_number) Let labelled trees ky and kn have full effects Y and N, at a label, wherever P
    holds; let P be kept when number i moves; and let Y and N commute with every map on number i. Then for every
    yes/no tree t of one number's instruments, from every s where P holds and number i stands at t's start, there
    is a labelled tree whose full effect at that label is (eff t on i) · Y + ((1 − eff t) on i) · N.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_LabelledProcessTreesTheirBareTreeTheLabelOfEachLeafTheFullEffectOfALabelATreeWithALabelledTreeSetAtEachEndAndAReadWorldsLabelledTreeAsOneOfTheHeldWorld
import Theorems.Thm_APFSib_every_gate_tree_of_the_read_world_is_one_of_the_held_world_so_for_the_one_world_given_the_prep_the_held_worlds_joint_fragment_meets_KProcessUnitary

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.CZResource APFSib.ResWorld APFSib.ResWorldThm APFSib.JointFrag APFSib.JointFragH
  APFSib.HoldWorld APFSib.LabelTree APFSib.HeldOfThm

namespace APFSib.LabelTreeThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

section Generic

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {B : J → Type} {isem : ∀ s, B s → InstM ι J} {k : ℕ}

/-- A sum over the leaves of a labelled step is the sum, branch by branch, over the leaves of its children. -/
theorem lsum_step {β : Type} [AddCommMonoid β] (s : J) (b : B s)
    (child : (j : Fin (isem s b).n) → LTreeM B isem k ((isem s b).next j)) (F : Fin k → Matrix ι ι ℂ → β) :
    ∑ l, F (labelOf (LTreeM.step s b child) l) (leafKM (bare (LTreeM.step s b child)) l) =
      ∑ j, ∑ l' : Fin (leafNM (bare (child j))),
        F (labelOf (child j) l') (leafKM (bare (child j)) l' * (isem s b).K j) :=
  (Fintype.sum_equiv (finSigmaFinEquiv (n := fun j => leafNM (bare (child j)))).symm _
    (fun x : (Σ j, Fin (leafNM (bare (child j)))) =>
      F (labelOf (child x.1) x.2) (leafKM (bare (child x.1)) x.2 * (isem s b).K x.1))
    (fun _ => rfl)).trans (Fintype.sum_sigma _)

/-- The full effect of a label is the sum, over the leaves with that label, of the leaf map's adjoint times the
leaf map. -/
theorem fullEff_leaves {s : J} (T : LTreeM B isem k s) (o : Fin k) :
    fullEff T o = ∑ l, if labelOf T l = o then (leafKM (bare T) l)ᴴ * leafKM (bare T) l else 0 := by
  induction T with
  | leaf s o' =>
    show (if o' = o then (1 : Matrix ι ι ℂ) else 0) =
      ∑ _l : Fin 1, if o' = o then (1 : Matrix ι ι ℂ)ᴴ * 1 else 0
    rw [Fin.sum_univ_one, Matrix.conjTranspose_one, Matrix.mul_one]
  | step s b child ih =>
    rw [lsum_step s b child (fun o' K => if o' = o then Kᴴ * K else 0)]
    show ∑ j, ((isem s b).K j)ᴴ * fullEff (child j) o * (isem s b).K j = _
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ih j, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun l' _ => ?_)
    by_cases h : labelOf (child j) l' = o
    · simp only [h, if_true, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    · simp only [h, if_false, Matrix.mul_zero, Matrix.zero_mul]

/-- The full effect of a tree with labelled trees set at its ends: the sum over the tree's leaves of the leaf map's
adjoint, the full effect of the tree set at that leaf's end, and the leaf map. -/
theorem fullEff_graft {s : J} (t : TreeM B isem s) (f : ∀ s', LTreeM B isem k s') (o : Fin k) :
    fullEff (graftL t f) o = ∑ l, (leafKM t l)ᴴ * fullEff (f (leafEndM t l)) o * leafKM t l := by
  induction t with
  | done s =>
    show fullEff (f s) o = ∑ _l : Fin 1, (1 : Matrix ι ι ℂ)ᴴ * fullEff (f s) o * 1
    rw [Fin.sum_univ_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  | step s b child ih =>
    rw [sum_step s b child (fun K e => Kᴴ * fullEff (f e) o * K)]
    show ∑ j, ((isem s b).K j)ᴴ * fullEff (graftL (child j) f) o * (isem s b).K j = _
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ih j, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun l' _ => ?_)
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

end Generic

section FourNumbers

variable {J : Type} {B : J → Type} {isem : ∀ s, B s → InstM W4 J} {k : ℕ}

/-- A map on the carriers beside one on the helpers is the sum, over the helpers' last corners, of the reading's
adjoint, the map, and the reading. -/
theorem kron_read (M : M4) : ∑ h, (readOut h)ᴴ * M * readOut h = APFTarget.kron M (1 : M4) := by
  have e : ∀ h, (readOut h)ᴴ * M * readOut h = (readOut h)ᴴ * readOut h * APFTarget.kron M (1 : M4) := fun h => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, readOut_kron]
  rw [Finset.sum_congr rfl (fun h _ => e h), ← Finset.sum_mul, readOut_sum, Matrix.one_mul]

/-- The sum, over the leaves with a label and the helpers' last corners, of each carriers' map's adjoint times
itself is the full effect of the label between the helpers' start. -/
theorem label_sum {s : J} (T : LTreeM B isem k s) (o : Fin k) :
    (∑ q : Fin (leafNM (bare T)) × (Fin 2 × Fin 2), if decide (labelOf T q.1 = o) = true then
        (readOut q.2 * leafKM (bare T) q.1 * helpersIn)ᴴ * (readOut q.2 * leafKM (bare T) q.1 * helpersIn)
      else 0) = helpersInᴴ * fullEff T o * helpersIn := by
  rw [fullEff_leaves, Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases h : labelOf T l = o
  · have e : ∀ hh : Fin 2 × Fin 2,
        (readOut hh * leafKM (bare T) l * helpersIn)ᴴ * (readOut hh * leafKM (bare T) l * helpersIn) =
        helpersInᴴ * (leafKM (bare T) l)ᴴ * ((readOut hh)ᴴ * readOut hh) * (leafKM (bare T) l * helpersIn) :=
      fun hh => by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [h, decide_true, if_true]
    rw [Finset.sum_congr rfl (fun hh _ => e hh), ← Matrix.sum_mul, ← Matrix.mul_sum, readOut_sum, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  · simp only [h, decide_false, Bool.false_eq_true, if_false, Finset.sum_const_zero, Matrix.mul_zero,
      Matrix.zero_mul]

/-- Where every tree set at an end has a full effect of the form D ⊗ 1, the graft's effect on the carriers is the
sum, over the first tree's carriers' maps, of the map's adjoint, the D of that leaf's end, and the map. -/
theorem graft_carriers {s : J} (t : TreeM B isem s) (f : ∀ s', LTreeM B isem k s') (o : Fin k) (Dq : J → M4)
    (hf : ∀ s', fullEff (f s') o = APFTarget.kron (Dq s') (1 : M4)) :
    helpersInᴴ * fullEff (graftL t f) o * helpersIn =
      ∑ q : Fin (leafNM t) × (Fin 2 × Fin 2), (readOut q.2 * leafKM t q.1 * helpersIn)ᴴ * Dq (leafEndM t q.1) *
        (readOut q.2 * leafKM t q.1 * helpersIn) := by
  rw [fullEff_graft, Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [hf, ← kron_read]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem onWay4_mul (i : Fin 4) (X Y : M2') : onWay4 i X * onWay4 i Y = onWay4 i (X * Y) := by
  fin_cases i
  · simp only [Fin.zero_eta, onWay4_zero, kron_mulG, Matrix.one_mul]
  · simp only [Fin.mk_one, onWay4_one, kron_mulG, Matrix.one_mul]
  · simp only [Fin.reduceFinMk, onWay4_two, kron_mulG, Matrix.one_mul]
  · simp only [Fin.reduceFinMk, onWay4_three, kron_mulG, Matrix.one_mul]

theorem onWay4_ct (i : Fin 4) (X : M2') : (onWay4 i X)ᴴ = onWay4 i Xᴴ := by
  fin_cases i
  · simp only [Fin.zero_eta, onWay4_zero, kron_ctG, Matrix.conjTranspose_one]
  · simp only [Fin.mk_one, onWay4_one, kron_ctG, Matrix.conjTranspose_one]
  · simp only [Fin.reduceFinMk, onWay4_two, kron_ctG, Matrix.conjTranspose_one]
  · simp only [Fin.reduceFinMk, onWay4_three, kron_ctG, Matrix.conjTranspose_one]

theorem onWay4_sum {n : ℕ} (i : Fin 4) (X : Fin n → M2') : onWay4 i (∑ j, X j) = ∑ j, onWay4 i (X j) := by
  ext x y
  simp only [onWay4, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]

theorem onWay4_sub (i : Fin 4) (X Y : M2') : onWay4 i (X - Y) = onWay4 i X - onWay4 i Y := by
  ext x y
  simp only [onWay4, Matrix.of_apply, Matrix.sub_apply, sub_mul]

theorem onWay4_nought (i : Fin 4) : onWay4 i (0 : M2') = 0 := by
  ext x y
  simp only [onWay4, Matrix.of_apply, Matrix.zero_apply, zero_mul]

end FourNumbers

section TheJoint

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {k : ℕ}

/-- **The joint fragment's effect matrix of a labelled tree, read at a label,** is the full effect of the label
between the helpers' start. -/
theorem joint_effect_of_a_labelled_tree {s0 : Fin 4 → S} (T : LTreeM (JAct4 A meets) (jsem4 sem meets) k s0)
    (o : Fin k) :
    jointEffOp (bare T) (fun l => decide (labelOf T l = o)) = helpersInᴴ * fullEff T o * helpersIn :=
  label_sum T o

/-- The same in the world whose meetings are held or read. -/
theorem held_joint_effect_of_a_labelled_tree {s0 : Fin 4 → S}
    (T : LTreeM (JAct4H A meets) (jsem4H sem meets) k s0) (o : Fin k) :
    jointEffOpH (bare T) (fun l => decide (labelOf T l = o)) = helpersInᴴ * fullEff T o * helpersIn :=
  label_sum T o

/-- A labelled tree of the read world has the same full effect as a labelled tree of the held world. -/
theorem fullEff_heldL {s : Fin 4 → S} (T : LTreeM (JAct4 A meets) (jsem4 sem meets) k s) (o : Fin k) :
    fullEff (heldL T) o = fullEff T o := by
  induction T with
  | leaf s o' => rfl
  | step s b child ih =>
    show ∑ j, ((jsem4 sem meets s b).K j)ᴴ * fullEff (heldL (child j)) o * (jsem4 sem meets s b).K j =
      ∑ j, ((jsem4 sem meets s b).K j)ᴴ * fullEff (child j) o * (jsem4 sem meets s b).K j
    exact Finset.sum_congr rfl (fun j _ => by rw [ih j])

/-- **A yes/no tree of one number's instruments, run on one number of the four.** Let `ky` and `kn` have full
effects `Y` and `N` at the label `o` wherever `P` holds; let `P` be kept when number `i` moves; and let `Y` and `N`
commute with every map on number `i`. Then from every `s` where `P` holds and number `i` stands at the tree's
start there is a labelled tree whose full effect at `o` is (eff t on i) · Y + ((1 − eff t) on i) · N. -/
theorem a_yes_no_tree_on_one_number (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (i : Fin 4) (o : Fin k)
    (ky kn : ∀ s' : Fin 4 → S, LTreeM (JAct4 A meets) (jsem4 sem meets) k s')
    (P : (Fin 4 → S) → Prop) (hP : ∀ (s : Fin 4 → S) (x : S), P s → P (Function.update s i x))
    (Y N : Matrix W4 W4 ℂ) (hy : ∀ s', P s' → fullEff (ky s') o = Y) (hn : ∀ s', P s' → fullEff (kn s') o = N)
    (hYc : ∀ X : M2', Y * onWay4 i X = onWay4 i X * Y) (hNc : ∀ X : M2', N * onWay4 i X = onWay4 i X * N)
    {x : S} (t : Tree A sem x) :
    ∀ s : Fin 4 → S, s i = x → P s → ∃ T : LTreeM (JAct4 A meets) (jsem4 sem meets) k s,
      fullEff T o = onWay4 i (eff t) * Y + onWay4 i (1 - eff t) * N := by
  induction t with
  | yes x =>
    intro s _ hs
    refine ⟨ky s, ?_⟩
    rw [hy s hs]
    show Y = onWay4 i 1 * Y + onWay4 i (1 - 1) * N
    rw [APFSib.NearCorrThm.onWay4_id, sub_self, onWay4_nought, Matrix.one_mul, Matrix.zero_mul, add_zero]
  | no x =>
    intro s _ hs
    refine ⟨kn s, ?_⟩
    rw [hn s hs]
    show N = onWay4 i 0 * Y + onWay4 i (1 - 0) * N
    rw [onWay4_nought, sub_zero, APFSib.NearCorrThm.onWay4_id, Matrix.zero_mul, Matrix.one_mul, zero_add]
  | step x a child ih =>
    intro s hx hs
    subst hx
    have hk : ∀ j : Fin (sem (s i) a).n, ∃ T : LTreeM (JAct4 A meets) (jsem4 sem meets) k
        (Function.update s i ((sem (s i) a).next j)),
        fullEff T o = onWay4 i (eff (child j)) * Y + onWay4 i (1 - eff (child j)) * N :=
      fun j => ih j (Function.update s i ((sem (s i) a).next j)) (Function.update_self _ _ _) (hP s _ hs)
    choose Tc hTc using hk
    refine ⟨.step s (.inl ⟨i, a⟩) Tc, ?_⟩
    show ∑ j, (onWay4 i ((sem (s i) a).K j))ᴴ * fullEff (Tc j) o * onWay4 i ((sem (s i) a).K j) =
      onWay4 i (∑ j, ((sem (s i) a).K j)ᴴ * eff (child j) * (sem (s i) a).K j) * Y +
      onWay4 i (1 - ∑ j, ((sem (s i) a).K j)ᴴ * eff (child j) * (sem (s i) a).K j) * N
    have h1 : (1 : M2') - ∑ j, ((sem (s i) a).K j)ᴴ * eff (child j) * (sem (s i) a).K j =
        ∑ j, ((sem (s i) a).K j)ᴴ * (1 - eff (child j)) * (sem (s i) a).K j := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Finset.sum_sub_distrib, (sem (s i) a).sum_one]
    rw [h1, onWay4_sum, onWay4_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hTc j, onWay4_ct, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, hYc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, onWay4_mul, onWay4_mul]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, hNc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, onWay4_mul, onWay4_mul]

end TheJoint

end APFSib.LabelTreeThm

/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 329, 2026-12-01; not gated, not reviewed)
name: APFOne_a_labelled_tree_set_at_a_trees_ends_sums_its_leaves_through_the_first_trees_and_for_the_one_world_the_carriers_maps_on_each_answer_are_the_diagonal_pairs_instrument
title: A labelled tree set at a tree's ends sums its leaves through the first tree's; and for the one world the
 carriers' maps on each answer are the diagonal pair's instrument
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 11:18 Pacific: "proceed". This seat's NOTE of pass 328 (11:08),
 section 3, and MSG_348 (11:09): "That it is the sum of Cᴴ F C over the graft's leaves with answer o is a reading
 ... It is not typed." Rows 247 and 248 (pass 328: the_instrument_through_trees, the_effects_through_trees,
 kronF_onWay2, kron_F_one_split, the_register_reading, the_target), row 236 and row 233. Sib's labelled trees
 (lsum_step, fullEff_leaves, kron_read, joint_effect_of_a_labelled_tree, onWay4_ct, onWay4_mul, onWay4_sum,
 onWay4_nought), her sum_step and all_step (APFSib.HeldOfThm), her onWay4_id and kron_mulG.
status: PROVED, for all instruments in the first three items; the last is for the one world, conditional on trees
 near the register's CZ with each carrier (hcz, as in row 236).
statement: in words. The three held are the two carriers and the register (helper 2); helper 3 is the helper.
 1. (graft_sumX) For any X, the sum over a graft's leaves with answer o of Kᴴ X K is the sum over the first tree's
    leaves of Kᴴ (the same sum for the tree set at that leaf's end) K.
 2. (sumX_of_commuting) Where X commutes with the adjoint of every leaf map, that sum is X times the full effect.
 3. (carriers_sum, onWay2_comm_kronF) The sum over the leaves with answer o and the helpers' last corners of
    Cᴴ F C, C the carriers' map, is the sum of Kᴴ (F beside 1) K between the helpers' start; and F beside 1
    commutes with every map on the register.
 4. (lift_labelled_leaves) A labelled tree of one number's instruments runs on number i of the four, with full
    effect at each label that number's effect there, every leaf map a map on number i, and every end leaving the
    other three numbers where they were.
 5. (the last theorem) Given hcz, for every θ, every ε above nought and every s where Inv holds: a tree t from s
    with leaves on the three held beside helper 3, ending where Inv holds, and at every situation a labelled tree
    of readings of the register that leaves the other three numbers where they were, such that the graft's
    carriers' maps C on answer o have Σ Cᴴ F C at most ε Σ|F| from D_o F D_o for every F on the carriers, and
    the joint fragment's effect at answer o is at most ε from D_o D_o; D_0 = diag(cos θ), D_1 = diag(sin θ).
note: It types the reading that pass 328's NOTE left open: the instrument is said of the labelled tree's own
 leaves, which is the form a follow-on reads through. Not said: trees near the CZs (Sib's); the measurement
 clause (item 7). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_for_the_one_world_given_the_register_carrier_CZs_the_register_read_after_a_tree_near_the_steered_turn_gives_the_carriers_any_diagonal_pair_as_an_instrument

set_option autoImplicit false

open Matrix APFOne.Split APFOne.Steer APFSib.MTree APFSib.CZResource APFSib.ResWorld APFSib.Fragment
  APFSib.LabelTree APFSib.Steering APFSib.Tuple APFOne.Chain APFSib.JointFrag

namespace APFOne.InstrLeavesThm
open APFSib.ResWorldThm APFOne.SplitThm APFSib.LabelTreeThm APFOne.InstrThm APFOne.SteerThm
  APFOne.InstrOneWorldThm APFSib.HeldOfThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

section Generic

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {B : J → Type} {isem : ∀ s, B s → InstM ι J} {k : ℕ}

theorem graft_sumX {s : J} (t : TreeM B isem s) (f : ∀ s', LTreeM B isem k s') (o : Fin k) (X : Matrix ι ι ℂ) :
    (∑ l, if labelOf (graftL t f) l = o then
        (leafKM (bare (graftL t f)) l)ᴴ * X * leafKM (bare (graftL t f)) l else 0) =
      ∑ l, (leafKM t l)ᴴ * (∑ l', if labelOf (f (leafEndM t l)) l' = o then
        (leafKM (bare (f (leafEndM t l))) l')ᴴ * X * leafKM (bare (f (leafEndM t l))) l' else 0) * leafKM t l := by
  induction t with
  | done s =>
    show (∑ l, if labelOf (f s) l = o then (leafKM (bare (f s)) l)ᴴ * X * leafKM (bare (f s)) l else 0) =
      ∑ _l : Fin 1, (1 : Matrix ι ι ℂ)ᴴ * (∑ l', if labelOf (f s) l' = o then
        (leafKM (bare (f s)) l')ᴴ * X * leafKM (bare (f s)) l' else 0) * 1
    rw [Fin.sum_univ_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  | step s b child ih =>
    rw [sum_step s b child (fun K e => Kᴴ * (∑ l', if labelOf (f e) l' = o then
        (leafKM (bare (f e)) l')ᴴ * X * leafKM (bare (f e)) l' else 0) * K)]
    show (∑ l, if labelOf (LTreeM.step s b fun j => graftL (child j) f) l = o then
        (leafKM (bare (LTreeM.step s b fun j => graftL (child j) f)) l)ᴴ * X *
          leafKM (bare (LTreeM.step s b fun j => graftL (child j) f)) l else 0) = _
    rw [lsum_step s b (fun j => graftL (child j) f) (fun o' K => if o' = o then Kᴴ * X * K else 0)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e1 : ∀ l' : Fin (leafNM (bare (graftL (child j) f))),
        (if labelOf (graftL (child j) f) l' = o then
          (leafKM (bare (graftL (child j) f)) l' * (isem s b).K j)ᴴ * X *
            (leafKM (bare (graftL (child j) f)) l' * (isem s b).K j) else 0) =
        ((isem s b).K j)ᴴ * (if labelOf (graftL (child j) f) l' = o then
          (leafKM (bare (graftL (child j) f)) l')ᴴ * X * leafKM (bare (graftL (child j) f)) l' else 0) *
          (isem s b).K j := by
      intro l'
      split_ifs
      · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      · simp
    rw [Finset.sum_congr rfl (fun l' _ => e1 l'), ← Finset.sum_mul, ← Finset.mul_sum, ih j, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun l' _ => ?_)
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem sumX_of_commuting {s : J} (T : LTreeM B isem k s) (o : Fin k) (X : Matrix ι ι ℂ)
    (hX : ∀ l, X * (leafKM (bare T) l)ᴴ = (leafKM (bare T) l)ᴴ * X) :
    (∑ l, if labelOf T l = o then (leafKM (bare T) l)ᴴ * X * leafKM (bare T) l else 0) = X * fullEff T o := by
  rw [fullEff_leaves, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  split_ifs
  · rw [← hX l, Matrix.mul_assoc]
  · simp

end Generic

section FourNumbers

variable {J : Type} {B : J → Type} {isem : ∀ s, B s → InstM W4 J} {k : ℕ}

theorem carriers_sum {s : J} (T : LTreeM B isem k s) (o : Fin k) (F : M4) :
    (∑ q : Fin (leafNM (bare T)) × (Fin 2 × Fin 2), if labelOf T q.1 = o then
        (readOut q.2 * leafKM (bare T) q.1 * helpersIn)ᴴ * F * (readOut q.2 * leafKM (bare T) q.1 * helpersIn)
      else 0) =
      helpersInᴴ * (∑ l, if labelOf T l = o then
        (leafKM (bare T) l)ᴴ * APFTarget.kron F (1 : M4) * leafKM (bare T) l else 0) * helpersIn := by
  rw [Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases h : labelOf T l = o
  · have e : ∀ hh : Fin 2 × Fin 2,
        (readOut hh * leafKM (bare T) l * helpersIn)ᴴ * F * (readOut hh * leafKM (bare T) l * helpersIn) =
        helpersInᴴ * (leafKM (bare T) l)ᴴ * ((readOut hh)ᴴ * F * readOut hh) * (leafKM (bare T) l * helpersIn) :=
      fun hh => by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [h, if_true]
    rw [Finset.sum_congr rfl (fun hh _ => e hh), ← Matrix.sum_mul, ← Matrix.mul_sum, kron_read]
    simp only [Matrix.mul_assoc]
  · simp only [h, if_false, Finset.sum_const_zero, Matrix.mul_zero, Matrix.zero_mul]

theorem onWay2_comm_kronF (F : M4) (M : M2') :
    APFTarget.kron F (1 : M4) * onWay4 2 M = onWay4 2 M * APFTarget.kron F (1 : M4) := by
  rw [kronF_onWay2, kron_F_one_split, APFOne.RegisterThm.onWay4_two_split, kronS_mul,
    APFSib.ResWorldThm.kron_mulG, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]

end FourNumbers

section Lift

variable {S : Type} {A : S → Type} {k : ℕ}

theorem lift_labelled_leaves (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (i : Fin 4) {x : S}
    (L : APFSib.Measure.LTree A sem k x) :
    ∀ s : Fin 4 → S, s i = x → ∃ T : LTreeM (JAct4 A meets) (jsem4 sem meets) k s,
      (∀ o, fullEff T o = onWay4 i (eff (APFSib.Measure.yesAt o L))) ∧
      (∀ l, ∃ M : M2', leafKM (bare T) l = onWay4 i M) ∧
      (∀ l, ∀ i', i' ≠ i → leafEndM (bare T) l i' = s i') := by
  induction L with
  | leaf x o' =>
    intro s _
    refine ⟨.leaf s o', fun o => ?_, fun _ => ⟨1, (APFSib.NearCorrThm.onWay4_id i).symm⟩, fun _ _ _ => rfl⟩
    show (if o' = o then (1 : Matrix W4 W4 ℂ) else 0) =
      onWay4 i (eff (if o' = o then Tree.yes x else Tree.no x))
    by_cases h : o' = o
    · rw [if_pos h, if_pos h]
      exact (APFSib.NearCorrThm.onWay4_id i).symm
    · rw [if_neg h, if_neg h]
      exact (onWay4_nought i).symm
  | step x a child ih =>
    intro s hx
    subst hx
    have hk : ∀ j : Fin (sem (s i) a).n, ∃ T : LTreeM (JAct4 A meets) (jsem4 sem meets) k
        (Function.update s i ((sem (s i) a).next j)),
        (∀ o, fullEff T o = onWay4 i (eff (APFSib.Measure.yesAt o (child j)))) ∧
        (∀ l, ∃ M : M2', leafKM (bare T) l = onWay4 i M) ∧
        (∀ l, ∀ i', i' ≠ i → leafEndM (bare T) l i' = Function.update s i ((sem (s i) a).next j) i') :=
      fun j => ih j _ (Function.update_self _ _ _)
    choose Tc hTc hTl hTe using hk
    refine ⟨.step s (.inl ⟨i, a⟩) Tc, fun o => ?_, ?_, ?_⟩
    · show ∑ j, (onWay4 i ((sem (s i) a).K j))ᴴ * fullEff (Tc j) o * onWay4 i ((sem (s i) a).K j) =
        onWay4 i (∑ j, ((sem (s i) a).K j)ᴴ * eff (APFSib.Measure.yesAt o (child j)) * (sem (s i) a).K j)
      rw [onWay4_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hTc j, onWay4_ct, onWay4_mul, onWay4_mul]
    · exact (all_step (isem := jsem4 sem meets) s (Sum.inl ⟨i, a⟩ : JAct4 A meets s) (fun j => bare (Tc j)) (fun K _ => ∃ M : M2', K = onWay4 i M)).mpr
        (fun j l' => by
          obtain ⟨M, hM⟩ := hTl j l'
          exact ⟨M * (sem (s i) a).K j, by
            show leafKM (bare (Tc j)) l' * onWay4 i ((sem (s i) a).K j) = _
            rw [hM, onWay4_mul]⟩)
    · exact (all_step (isem := jsem4 sem meets) s (Sum.inl ⟨i, a⟩ : JAct4 A meets s) (fun j => bare (Tc j)) (fun _ e => ∀ i', i' ≠ i → e i' = s i')).mpr
        (fun j l' i' hi' => (hTe j l' i' hi').trans (Function.update_of_ne hi' _ _))

end Lift

section TheOneWorld

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

theorem for_the_one_world_given_the_register_carrier_CZs_a_labelled_tree_gives_the_carriers_any_diagonal_pair_as_an_instrument_on_its_own_leaves
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (meets : Sit → Sit → Bool) (Inv : (Fin 4 → Sit) → Prop)
    (hInv : ∀ (s : Fin 4 → Sit) (y : Sit), APFOne.Parity.par y.2.2 = APFOne.Parity.par (s 2).2.2 → Inv s →
      Inv (Function.update s 2 y))
    (hcz : ∀ i : Fin 2, ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit, Inv s →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s,
        ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 δ t (czR i))
    (θ : Fin 2 × Fin 2 → ℝ) (ε : ℝ) (hε : 0 < ε) (s : Fin 4 → Sit) (hs : Inv s) :
    ∃ (t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s)
      (f : ∀ s' : Fin 4 → Sit, LTreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) 2 s'),
      ProductLeavesS split3 t ∧ EndsIn Inv t ∧
      (∀ s' l i', i' ≠ 2 → leafEndM (bare (f s')) l i' = s' i') ∧
      (∀ (F : M4) (o : Fin 2) (c c' : Fin 2 × Fin 2),
        ‖((∑ q : Fin (leafNM (bare (graftL t f))) × (Fin 2 × Fin 2), if labelOf (graftL t f) q.1 = o then
            (readOut q.2 * leafKM (bare (graftL t f)) q.1 * helpersIn)ᴴ * F *
              (readOut q.2 * leafKM (bare (graftL t f)) q.1 * helpersIn) else 0) -
          (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ)) * F *
            (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ)) :
            M4) c c'‖ ≤ ε * ∑ a, ∑ b, ‖F a b‖) ∧
      (∀ (o : Fin 2) (c c' : Fin 2 × Fin 2),
        ‖(jointEffOp (bare (graftL t f)) (fun l => decide (labelOf (graftL t f) l = o)) -
          (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ)) *
            (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ)) :
            M4) c c'‖ ≤ ε) := by
  have hc := fun s b => APFSib.ResWorldThm.jsem4_complete sem meets s b
  have hQ : steer θ * regTurn (-(Real.pi / 4)) ∈ Submonoid.closure steerGates :=
    Submonoid.mul_mem _ (steer_in_closure θ) (Submonoid.subset_closure (Or.inr (Or.inr ⟨_, rfl⟩)))
  obtain ⟨t, hprod, hends, ht⟩ := APFOne.SplitThm.the_three_held_and_one_helper hc Inv steerGates
    (fun g hg => ⟨steerGates_unitary g hg, fun δ hδ s hs => by
      rcases hg with rfl | rfl | ⟨φ, rfl⟩
      · exact hcz 0 δ hδ s hs
      · exact hcz 1 δ hδ s hs
      · exact APFOne.RegisterThm.for_the_one_world_every_turn_of_the_register_is_approached sem h0 h2 meets Inv
          hInv (ryM φ) (ryM_unitary φ) δ hδ s hs⟩)
    (steer θ * regTurn (-(Real.pi / 4))) hQ (ε / 16) (by positivity) s hs
  have hf : ∀ s' : Fin 4 → Sit, ∃ T : LTreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) 2 s',
      ∃ Gs : Fin 2 → M2', (∀ o, fullEff T o = onWay4 2 (Gs o)) ∧
        (∀ o a b, ‖(Gs o - Matrix.single o o (1 : ℂ)) a b‖ ≤ ε / 256) ∧
        (∀ l, ∃ M : M2', leafKM (bare T) l = onWay4 2 M) ∧
        (∀ l i', i' ≠ 2 → leafEndM (bare T) l i' = s' i') := by
    intro s'
    obtain ⟨L, hL⟩ := the_register_reading sem h0 h1 h2 h3 (s' 2) (ε / 256) (by positivity)
    obtain ⟨T, hT, hTl, hTe⟩ := lift_labelled_leaves sem meets 2 L s' rfl
    exact ⟨T, fun o => eff (APFSib.Measure.yesAt o L), hT, hL, hTl, hTe⟩
  choose f G hfG hGn hfl hfe using hf
  refine ⟨t, f, hprod, hends, hfe, fun F o c c' => ?_, fun o c c' => ?_⟩
  · have hsum : (∑ q : Fin (leafNM (bare (graftL t f))) × (Fin 2 × Fin 2), if labelOf (graftL t f) q.1 = o then
        (readOut q.2 * leafKM (bare (graftL t f)) q.1 * helpersIn)ᴴ * F *
          (readOut q.2 * leafKM (bare (graftL t f)) q.1 * helpersIn) else 0) =
        helpersInᴴ * (∑ l, (leafKM t l)ᴴ * (APFTarget.kron F 1 * onWay4 2 (G (leafEndM t l) o)) * leafKM t l) *
          helpersIn := by
      rw [carriers_sum, graft_sumX]
      congr 2
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [sumX_of_commuting, hfG]
      intro l'
      obtain ⟨M, hM⟩ := hfl (leafEndM t l) l'
      rw [hM, onWay4_ct, onWay2_comm_kronF]
    rw [hsum]
    have h := the_instrument_through_trees hc t _ (ε / 16) ht G (ε / 256) (by positivity) o
      (fun s' a b => hGn s' o a b) F c c'
    rw [the_target θ F o] at h
    have hnF : 0 ≤ ∑ a, ∑ b, ‖F a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine h.trans ?_
    nlinarith
  · rw [joint_effect_of_a_labelled_tree]
    have h := the_effects_through_trees hc t _ (ε / 16) ht f G hfG (ε / 256) (by positivity) o o
      (fun s' a b => hGn s' o a b) c c'
    rw [the_target θ 1 o, Matrix.mul_one] at h
    refine h.trans ?_
    linarith

end TheOneWorld

end APFOne.InstrLeavesThm

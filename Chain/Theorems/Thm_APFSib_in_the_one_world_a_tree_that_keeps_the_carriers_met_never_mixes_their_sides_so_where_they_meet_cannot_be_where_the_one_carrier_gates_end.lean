/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_in_the_one_world_a_tree_that_keeps_the_carriers_met_never_mixes_their_sides_so_where_they_meet_cannot_be_where_the_one_carrier_gates_end
title: In the one world, a tree that keeps the carriers met never mixes their sides; so where they meet cannot be
 where the one-carrier gates end
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 16:53 Pacific: "proceed as advised" (RULING of 16:54: when two ways meet, at one place
 with one heading, the meeting is a hold of their joint); 17:30: "OK, good proceed. Let's get after it goes as far as
 you can." This seat's held world (APFSib.HoldWorld, APFSib.HoldWorldThm) and its joint fragment
 (APFSib.JointFragHThm); the one world's instruments as the builder's row 173 gives them; the raw gadget's maps
 (gadgetRaw_K, gadget_K0 to gadget_K3), worldGadget_eq, worldXread_eq, worldWeak_eq; the quarter word's branches
 (APFOne.QuarterRaw); the builder's chaining (APFOne.Chain: chanW, NearR, EndsIn; APFOne.ChainThm.sw_single).
status: THEOREMS. A limit on the route of the held world's approach where the carriers meet; not a ruling.
statement:
 1. block_mul, block_diagonal, onWay4_block_of_diag, onWay4_block_helper, carrier_block: maps on the four numbers that
    never take a corner of the carriers to another.
 2. apart_has_an_apart_leaf: where no instrument forces a number onto a given place, a tree that starts with the two
    carriers apart has a leaf where they are still apart.
 3. kept_together_leaves_never_mix_the_carriers, kept_together_carriers_maps, kept_together_misses_the_flip: where,
    further, an instrument whose every branch keeps a number's place has diagonal maps, a tree that starts and ends
    on every leaf with the carriers at one place never takes a corner of the carriers to another, and so is never
    nearer than one to the flip on the first carrier.
 4. the_one_worlds_instruments_force_no_place, the_one_worlds_keeping_instruments_are_diagonal: the one world's four
    instruments meet both conditions, for the place and context together. The x-reading and the quarter word always
    move the context, and each has a branch away from any given place; the clean and weak gadgets stay and are
    diagonal.
 5. in_the_one_world_a_tree_that_keeps_the_carriers_met_never_mixes_their_sides: for the one world's instruments and
    any rule by which two situations meet only at one context and one place, a tree of the world whose meetings are
    held or read, starting and ending on every leaf where the carriers meet, has carriers' maps that keep every
    corner of the carriers, and is never nearer than one to the flip.
 6. in_the_one_world_no_condition_where_the_carriers_meet_carries_the_one_carrier_gates: so no condition that holds
    somewhere, and only where the carriers meet, has one-carrier gate trees ending where it holds. The hypotheses of
    every_unitary_on_rank_four_is_approached_where_the_carriers_meet, and of the joint fragment's KProcessUnitary
    where the carriers meet, are never met in the one world.
 7. oneWorldMeets_one_place: the meeting rule of one place and one context is such a rule.
note: The trees in item 3 are required to end where the carriers meet on every leaf, whatever its weight; a tree whose
 carriers come back together with weight near one is not covered. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFSib_the_joint_fragment_of_the_world_whose_meetings_are_held_has_a_sound_representation_of_rank_four_and_where_the_carriers_meet_meets_KProcessUnitary_with_no_CZ_tree
import Theorems.Thm_APFSib_the_one_worlds_raw_clean_gadget_and_x_reading_their_branch_maps_from_the_worlds_runs_sum_to_one_once_scaled_and_each_branch_has_the_turns_or_the_readings_shape
import Theorems.Thm_APFSib_at_every_situation_either_way_carrying_the_one_worlds_clean_gadget_and_x_reading_have_the_turns_and_readings_shapes_and_with_a_quarter_instrument_give_the_effect_and_state_parts
import Theorems.Thm_APFSib_at_every_situation_the_one_worlds_weak_gadget_with_the_partner_held_raw_in_a_coin_of_weights_one_to_two_sums_to_one_and_reads_the_carriers_sides_a_third_to_two_thirds

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.CZResource APFOne.Chain APFSib.HoldWorld

namespace APFSib.TogetherThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "flipX" => (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)

section Blocks

theorem block_mul (M N : Matrix W4 W4 ℂ) (hM : ∀ x y : W4, x.1 ≠ y.1 → M x y = 0)
    (hN : ∀ x y : W4, x.1 ≠ y.1 → N x y = 0) : ∀ x y : W4, x.1 ≠ y.1 → (M * N) x y = 0 := by
  intro x y hxy
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun z _ => ?_)
  by_cases hz : x.1 = z.1
  · rw [hN z y (fun h => hxy (hz.trans h)), mul_zero]
  · rw [hM x z hz, zero_mul]

theorem block_diagonal (d : W4 → ℂ) : ∀ x y : W4, x.1 ≠ y.1 → Matrix.diagonal d x y = 0 :=
  fun _ _ hxy => Matrix.diagonal_apply_ne d (fun h => hxy (congrArg Prod.fst h))

theorem side4_zero (w : W4) : side4 0 w = w.1.1 := rfl
theorem side4_one (w : W4) : side4 1 w = w.1.2 := rfl

theorem onWay4_block_of_diag (i : Fin 4) (K : Matrix (Fin 2) (Fin 2) ℂ) (hK : ∀ c c' : Fin 2, c ≠ c' → K c c' = 0) :
    ∀ x y : W4, x.1 ≠ y.1 → onWay4 i K x y = 0 := by
  intro x y hxy
  simp only [onWay4, Matrix.of_apply]
  by_cases hs : side4 i x = side4 i y
  · by_cases hk : ∀ k : Fin 4, k ≠ i → side4 k x = side4 k y
    · exfalso
      have hall : ∀ k, side4 k x = side4 k y := fun k => by
        by_cases hki : k = i
        · rw [hki]; exact hs
        · exact hk k hki
      exact hxy (Prod.ext (hall 0) (hall 1))
    · rw [if_neg hk, mul_zero]
  · rw [hK _ _ hs, zero_mul]

theorem onWay4_block_helper (i : Fin 4) (hi0 : i ≠ 0) (hi1 : i ≠ 1) (K : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ x y : W4, x.1 ≠ y.1 → onWay4 i K x y = 0 := by
  intro x y hxy
  simp only [onWay4, Matrix.of_apply]
  have hk : ¬ ∀ k : Fin 4, k ≠ i → side4 k x = side4 k y := fun hk =>
    hxy (Prod.ext (hk 0 (Ne.symm hi0)) (hk 1 (Ne.symm hi1)))
  rw [if_neg hk, mul_zero]

theorem carrier_block (M : Matrix W4 W4 ℂ) (hM : ∀ x y : W4, x.1 ≠ y.1 → M x y = 0) (h : Fin 2 × Fin 2)
    (w : Fin 2 × Fin 2 → ℂ) : ∀ y c : Fin 2 × Fin 2, y ≠ c → (readOut h * M * resIn w) y c = 0 := by
  intro y c hyc
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun z _ => ?_)
  by_cases hz : z.1 = c
  · have hin : (readOut h * M) y z = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      by_cases hx : x.1 = y ∧ x.2 = h
      · rw [hM x z (by rw [hx.1, hz]; exact hyc), mul_zero]
      · simp only [readOut, Matrix.of_apply, if_neg hx, zero_mul]
    rw [hin, zero_mul]
  · simp only [resIn, Matrix.of_apply, if_neg hz, mul_zero]

theorem conj_rank_one_zero (K : M4) (v : Fin 2 × Fin 2 → ℂ) (i : Fin 2 × Fin 2) (hK : ∀ a, v a ≠ 0 → K i a = 0)
    (i' : Fin 2 × Fin 2) : (K * vecMulVec v (star v) * Kᴴ) i i' = 0 := by
  have hrow : ∀ b, (K * vecMulVec v (star v)) i b = 0 := by
    intro b
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    by_cases ha : v a = 0
    · simp [Matrix.vecMulVec_apply, ha]
    · rw [hK a ha, zero_mul]
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero (fun b _ => by rw [hrow b, zero_mul])

theorem flip_entry :
    (APFTarget.kron flipX (1 : Matrix (Fin 2) (Fin 2) ℂ) *
      vecMulVec (Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ)) (star (Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ))) *
      (APFTarget.kron flipX (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ) ((1 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (0 : Fin 2)) = 1 := by
  simp [Matrix.mul_apply, APFTarget.kron, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply]

end Blocks

section Trees

variable {S : Type} {A : S → Type} {P : Type}

theorem leafEnd_at {meets : S → S → Bool} {sem : ∀ s, A s → Inst S} (s : Fin 4 → S) (b : JAct4H A meets s)
    (child : (j : Fin (jsem4H sem meets s b).n) → TreeM (JAct4H A meets) (jsem4H sem meets) ((jsem4H sem meets s b).next j))
    (j : Fin (jsem4H sem meets s b).n) (l' : Fin (leafNM (child j))) :
    leafEndM (TreeM.step s b child) (finSigmaFinEquiv ⟨j, l'⟩) = leafEndM (child j) l' := by
  have key : ∀ σ : (Σ j, Fin (leafNM (child j))), σ = ⟨j, l'⟩ → leafEndM (child σ.1) σ.2 = leafEndM (child j) l' := by
    rintro σ rfl
    rfl
  exact key _ (Equiv.symm_apply_apply _ _)

theorem leafK_at {meets : S → S → Bool} {sem : ∀ s, A s → Inst S} (s : Fin 4 → S) (b : JAct4H A meets s)
    (child : (j : Fin (jsem4H sem meets s b).n) → TreeM (JAct4H A meets) (jsem4H sem meets) ((jsem4H sem meets s b).next j))
    (j : Fin (jsem4H sem meets s b).n) (l' : Fin (leafNM (child j))) :
    leafKM (TreeM.step s b child) (finSigmaFinEquiv ⟨j, l'⟩) = leafKM (child j) l' * (jsem4H sem meets s b).K j := by
  have key : ∀ σ : (Σ j, Fin (leafNM (child j))), σ = ⟨j, l'⟩ →
      leafKM (child σ.1) σ.2 * (jsem4H sem meets s b).K σ.1 = leafKM (child j) l' * (jsem4H sem meets s b).K j := by
    rintro σ rfl
    rfl
  exact key _ (Equiv.symm_apply_apply _ _)

/-- **Apart has an apart leaf.** Where no instrument forces a number onto a given place, every tree that starts with
the two carriers apart has a leaf where they are still apart. -/
theorem apart_has_an_apart_leaf (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (pos : S → P)
    (hn : ∀ x (a : A x), 0 < (sem x a).n)
    (hesc : ∀ x (a : A x) (p : P), pos x ≠ p → ∃ j, pos ((sem x a).next j) ≠ p) :
    ∀ {s : Fin 4 → S} (t : TreeM (JAct4H A meets) (jsem4H sem meets) s), pos (s 0) ≠ pos (s 1) →
      ∃ l, pos (leafEndM t l 0) ≠ pos (leafEndM t l 1) := by
  intro s t
  induction t with
  | done s => exact fun h => ⟨⟨0, Nat.one_pos⟩, h⟩
  | step s b child ih =>
    intro h
    obtain ⟨j, hj⟩ : ∃ j, pos ((jsem4H sem meets s b).next j 0) ≠ pos ((jsem4H sem meets s b).next j 1) := by
      rcases b with (⟨i, a⟩ | p) | p
      · show ∃ j, pos (Function.update s i ((sem (s i) a).next j) 0) ≠
          pos (Function.update s i ((sem (s i) a).next j) 1)
        by_cases hi0 : i = 0
        · subst hi0
          obtain ⟨j, hj⟩ := hesc (s 0) a (pos (s 1)) h
          exact ⟨j, by rwa [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]⟩
        · by_cases hi1 : i = 1
          · subst hi1
            obtain ⟨j, hj⟩ := hesc (s 1) a (pos (s 0)) (Ne.symm h)
            exact ⟨j, by
              rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)]
              exact Ne.symm hj⟩
          · exact ⟨⟨0, hn _ a⟩, by rwa [Function.update_of_ne (Ne.symm hi0), Function.update_of_ne (Ne.symm hi1)]⟩
      · exact ⟨(0 : Fin 2), h⟩
      · exact ⟨(0 : Fin 1), h⟩
    obtain ⟨l', hl'⟩ := ih j hj
    exact ⟨finSigmaFinEquiv ⟨j, l'⟩, by rw [leafEnd_at]; exact hl'⟩

theorem step_block (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (pos : S → P)
    (hdiag : ∀ x (a : A x), (∀ j, pos ((sem x a).next j) = pos x) →
      ∀ j (c c' : Fin 2), c ≠ c' → (sem x a).K j c c' = 0)
    {s : Fin 4 → S} (b : JAct4H A meets s) (h0 : pos (s 0) = pos (s 1))
    (hc : ∀ j, pos ((jsem4H sem meets s b).next j 0) = pos ((jsem4H sem meets s b).next j 1)) :
    ∀ j (x y : W4), x.1 ≠ y.1 → (jsem4H sem meets s b).K j x y = 0 := by
  rcases b with (⟨i, a⟩ | p) | p
  · intro j
    show ∀ x y : W4, x.1 ≠ y.1 → onWay4 i ((sem (s i) a).K j) x y = 0
    by_cases hi0 : i = 0
    · subst hi0
      have hkeep : ∀ j', pos ((sem (s 0) a).next j') = pos (s 0) := by
        intro j'
        have e := hc j'
        change pos (Function.update s 0 ((sem (s 0) a).next j') 0) =
          pos (Function.update s 0 ((sem (s 0) a).next j') 1) at e
        rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)] at e
        rw [e, h0]
      exact onWay4_block_of_diag 0 _ (hdiag (s 0) a hkeep j)
    · by_cases hi1 : i = 1
      · subst hi1
        have hkeep : ∀ j', pos ((sem (s 1) a).next j') = pos (s 1) := by
          intro j'
          have e := hc j'
          change pos (Function.update s 1 ((sem (s 1) a).next j') 0) =
            pos (Function.update s 1 ((sem (s 1) a).next j') 1) at e
          rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)] at e
          rw [← e, h0]
        exact onWay4_block_of_diag 1 _ (hdiag (s 1) a hkeep j)
      · exact onWay4_block_helper i hi0 hi1 _
  · intro j
    show ∀ x y : W4, x.1 ≠ y.1 → meetK4 p.1.1 p.1.2 _ x y = 0
    exact block_diagonal _
  · intro j
    show ∀ x y : W4, x.1 ≠ y.1 → meetHold4 p.1.1 p.1.2 x y = 0
    exact block_diagonal _

/-- **What is kept together never mixes the carriers' sides.** Where no instrument forces a number onto a given place,
and an instrument whose every branch keeps a number's place has diagonal maps, a tree that starts with the two carriers
at one place and ends with them at one place on every leaf has, along every leaf, a map that never takes a corner of
the carriers to another. -/
theorem kept_together_leaves_never_mix_the_carriers (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (pos : S → P)
    (hn : ∀ x (a : A x), 0 < (sem x a).n)
    (hesc : ∀ x (a : A x) (p : P), pos x ≠ p → ∃ j, pos ((sem x a).next j) ≠ p)
    (hdiag : ∀ x (a : A x), (∀ j, pos ((sem x a).next j) = pos x) →
      ∀ j (c c' : Fin 2), c ≠ c' → (sem x a).K j c c' = 0) :
    ∀ {s : Fin 4 → S} (t : TreeM (JAct4H A meets) (jsem4H sem meets) s), pos (s 0) = pos (s 1) →
      (∀ l, pos (leafEndM t l 0) = pos (leafEndM t l 1)) → ∀ l (x y : W4), x.1 ≠ y.1 → leafKM t l x y = 0 := by
  intro s t
  induction t with
  | done s =>
    intro _ _ _ x y hxy
    show (1 : Matrix W4 W4 ℂ) x y = 0
    exact Matrix.one_apply_ne (fun h => hxy (congrArg Prod.fst h))
  | step s b child ih =>
    intro h0 hl l
    have hc : ∀ j, pos ((jsem4H sem meets s b).next j 0) = pos ((jsem4H sem meets s b).next j 1) := by
      intro j
      by_contra hne
      obtain ⟨l', hl'⟩ := apart_has_an_apart_leaf sem meets pos hn hesc (child j) hne
      have e := hl (finSigmaFinEquiv ⟨j, l'⟩)
      rw [leafEnd_at] at e
      exact hl' e
    obtain ⟨j, l', rfl⟩ : ∃ j l', l = finSigmaFinEquiv ⟨j, l'⟩ :=
      ⟨_, _, (Equiv.apply_symm_apply finSigmaFinEquiv l).symm⟩
    rw [leafK_at]
    exact block_mul _ _ (ih j (hc j) (fun l'' => by
      have e := hl (finSigmaFinEquiv ⟨j, l''⟩)
      rwa [leafEnd_at] at e) l') (step_block sem meets pos hdiag b h0 hc j)

theorem kept_together_carriers_maps (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (pos : S → P)
    (hn : ∀ x (a : A x), 0 < (sem x a).n)
    (hesc : ∀ x (a : A x) (p : P), pos x ≠ p → ∃ j, pos ((sem x a).next j) ≠ p)
    (hdiag : ∀ x (a : A x), (∀ j, pos ((sem x a).next j) = pos x) →
      ∀ j (c c' : Fin 2), c ≠ c' → (sem x a).K j c c' = 0)
    {s : Fin 4 → S} (t : TreeM (JAct4H A meets) (jsem4H sem meets) s) (h0 : pos (s 0) = pos (s 1))
    (hl : ∀ l, pos (leafEndM t l 0) = pos (leafEndM t l 1)) (q : Fin (leafNM t * 4)) :
    ∀ c c' : Fin 2 × Fin 2, c ≠ c' → carrierKH t q c c' = 0 :=
  carrier_block _ (kept_together_leaves_never_mix_the_carriers sem meets pos hn hesc hdiag t h0 hl _) _ _

theorem kept_together_misses_the_flip (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (pos : S → P)
    (hn : ∀ x (a : A x), 0 < (sem x a).n)
    (hesc : ∀ x (a : A x) (p : P), pos x ≠ p → ∃ j, pos ((sem x a).next j) ≠ p)
    (hdiag : ∀ x (a : A x), (∀ j, pos ((sem x a).next j) = pos x) →
      ∀ j (c c' : Fin 2), c ≠ c' → (sem x a).K j c c' = 0)
    {s : Fin 4 → S} (t : TreeM (JAct4H A meets) (jsem4H sem meets) s) (h0 : pos (s 0) = pos (s 1))
    (hl : ∀ l, pos (leafEndM t l 0) = pos (leafEndM t l 1)) (δ : ℝ) (hδ : δ < 1) :
    ¬ NearR δ t (APFTarget.kron flipX 1) := by
  intro hN
  have hb := kept_together_leaves_never_mix_the_carriers sem meets pos hn hesc hdiag t h0 hl
  have hz : chanW t (Pi.single ((0 : Fin 2), (0 : Fin 2)) 1)
      (vecMulVec (Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ)) (star (Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ))))
      ((1 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (0 : Fin 2)) = 0 := by
    unfold chanW
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero (fun q _ => conj_rank_one_zero _ _ _ (fun a ha => ?_) _)
    have ha0 : a = ((0 : Fin 2), (0 : Fin 2)) := by
      by_contra hne
      exact ha (by simp [hne])
    rw [ha0]
    exact carrier_block _ (hb q.1) q.2 _ _ _ (by decide)
  have h := hN (Pi.single ((0 : Fin 2), (0 : Fin 2)) 1) (Pi.single ((0 : Fin 2), (0 : Fin 2)) 1)
    ((1 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (0 : Fin 2))
  rw [Matrix.sub_apply, hz, Matrix.smul_apply, flip_entry, APFOne.ChainThm.sw_single] at h
  norm_num at h
  linarith

end Trees

section TheOneWorld

open APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFSib.WeakGadget APFPaper6.MarkGrid APFPaper6.TurnRule3

theorem gadgetRaw_diag {S' : Type} (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (w : Num4) (r : ℂ) (s : S') (j : Fin 4)
    (c c' : Fin 2) (h : c ≠ c') : (gadgetRaw k l p w r s).K j c c' = 0 := by
  obtain ⟨e0, e1, e2, e3⟩ := gadgetRaw_K k l p w r s
  fin_cases j
  · rw [show ((⟨0, by decide⟩ : Fin 4)) = 0 from rfl, e0, gadget_K0]
    fin_cases c <;> fin_cases c' <;> simp_all
  · rw [show ((⟨1, by decide⟩ : Fin 4)) = 1 from rfl, e1, gadget_K1]
    fin_cases c <;> fin_cases c' <;> simp_all
  · rw [show ((⟨2, by decide⟩ : Fin 4)) = 2 from rfl, e2, gadget_K2]
    fin_cases c <;> fin_cases c' <;> simp_all
  · rw [show ((⟨3, by decide⟩ : Fin 4)) = 3 from rfl, e3, gadget_K3]
    fin_cases c <;> fin_cases c' <;> simp_all

theorem gadget_raw_stays_and_diag (s : Sit) (R : RawInst Sit) (hR : R = worldGadget s) :
    ∀ j : Fin R.n, R.next j = s ∧ ∀ c c' : Fin 2, c ≠ c' → R.K j c c' = 0 := by
  subst hR
  rw [worldGadget_eq]
  exact fun j => ⟨rfl, gadgetRaw_diag _ _ _ _ _ _ j⟩

theorem weak_raw_stays_and_diag (s : Sit) (R : RawInst Sit) (hR : R = worldWeak s) :
    ∀ j : Fin R.n, R.next j = s ∧ ∀ c c' : Fin 2, c ≠ c' → R.K j c c' = 0 := by
  subst hR
  rw [worldWeak_eq]
  exact fun j => ⟨rfl, gadgetRaw_diag _ _ _ _ _ _ j⟩

theorem ahead_ne_behind' (k : Fin 3) (p : V3) : ahead k p ≠ behind k p := by
  intro h
  fin_cases k <;> simp only [ahead, behind, V3.mk.injEq] at h <;> omega

theorem xread_raw_apart (s : Sit) (R : RawInst Sit) (hR : R = worldXread s) (p : Fin 3 × V3) :
    ∃ j : Fin R.n, ((R.next j).2.1, (R.next j).2.2) ≠ p := by
  subst hR
  rw [worldXread_eq]
  by_cases hp : (s.2.1 + 1, ahead (s.2.1 + 1) s.2.2) = p
  · refine ⟨(2 : Fin 8), fun h => ?_⟩
    have h' : (s.2.1 + 1, behind (s.2.1 + 1) s.2.2) = p := h
    rw [← hp, Prod.mk.injEq] at h'
    exact ahead_ne_behind' _ _ h'.2.symm
  · exact ⟨(0 : Fin 8), hp⟩

theorem qw_first_succeeds (c : Fin 3) :
    (qwBranch c 0).1 = true ∧ ¬ ((qwBranch c 0).2.2.1.x = 0 ∧ (qwBranch c 0).2.2.1.y = 0 ∧
      (qwBranch c 0).2.2.1.z = 0) := by
  fin_cases c <;> simp [qwBranch]

theorem qw_sixteenth_misses (c : Fin 3) : (qwBranch c 16).1 = false := by
  fin_cases c <;> simp [qwBranch]

theorem quarter_raw_apart (s : Sit) (R : RawInst Sit) (hR : R = quarterRaw s) (p : Fin 3 × V3) :
    ∃ j : Fin R.n, ((R.next j).2.1, (R.next j).2.2) ≠ p := by
  subst hR
  obtain ⟨hs, hv⟩ := qw_first_succeeds s.2.1
  by_cases hp : (s.2.1 + 1, s.2.2) = p
  · refine ⟨(0 : Fin 32), fun h => ?_⟩
    have h' : ((quarterNext s 0).2.1, (quarterNext s 0).2.2) = p := h
    simp only [quarterNext, hs, if_true] at h'
    rw [← hp, Prod.mk.injEq] at h'
    apply hv
    have ex := congrArg V3.x h'.2
    have ey := congrArg V3.y h'.2
    have ez := congrArg V3.z h'.2
    simp only [APFOne.TubeForm.vadd] at ex ey ez
    exact ⟨by omega, by omega, by omega⟩
  · refine ⟨(16 : Fin 32), fun h => hp ?_⟩
    have h' : ((quarterNext s 16).2.1, (quarterNext s 16).2.2) = p := h
    simp only [quarterNext, qw_sixteenth_misses, Bool.false_eq_true, if_false] at h'
    exact h'

/-- **In the one world, a place and a context are never forced.** Each of the four instruments, at every situation,
has a branch that does not end at any given context and place, unless it starts away from them and stays. -/
theorem the_one_worlds_instruments_force_no_place
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = worldWeak s)
    (x : Sit) (a : Fin 4) (p : Fin 3 × V3) (hx : (x.2.1, x.2.2) ≠ p) :
    ∃ j, (((sem x a).next j).2.1, ((sem x a).next j).2.2) ≠ p := by
  have hn0 : 0 < (sem x 0).n :=
    lt_of_lt_of_le (by norm_num) (APFSib.HoldWorldThm.the_one_worlds_instruments_have_two_branches sem h0 h1 h2 h3 x 0)
  have hn3 : 0 < (sem x 3).n :=
    lt_of_lt_of_le (by norm_num) (APFSib.HoldWorldThm.the_one_worlds_instruments_have_two_branches sem h0 h1 h2 h3 x 3)
  have c0 : ∃ j, (((sem x 0).next j).2.1, ((sem x 0).next j).2.2) ≠ p := by
    refine ⟨⟨0, hn0⟩, ?_⟩
    have e := (gadget_raw_stays_and_diag x _ (h0 x) ⟨0, hn0⟩).1
    change (sem x 0).next ⟨0, hn0⟩ = x at e
    rw [e]
    exact hx
  have c3 : ∃ j, (((sem x 3).next j).2.1, ((sem x 3).next j).2.2) ≠ p := by
    refine ⟨⟨0, hn3⟩, ?_⟩
    have e := (weak_raw_stays_and_diag x _ (h3 x) ⟨0, hn3⟩).1
    change (sem x 3).next ⟨0, hn3⟩ = x at e
    rw [e]
    exact hx
  fin_cases a
  · exact c0
  · exact xread_raw_apart x _ (h1 x) p
  · exact quarter_raw_apart x _ (h2 x) p
  · exact c3

/-- **In the one world, an instrument whose every branch keeps a number's context and place has diagonal maps.**
Only the clean and weak gadgets keep them, and their maps are diagonal. -/
theorem the_one_worlds_keeping_instruments_are_diagonal
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = worldWeak s)
    (x : Sit) (a : Fin 4)
    (hk : ∀ j, (((sem x a).next j).2.1, ((sem x a).next j).2.2) = (x.2.1, x.2.2)) :
    ∀ j (c c' : Fin 2), c ≠ c' → (sem x a).K j c c' = 0 := by
  fin_cases a
  · exact fun j => (gadget_raw_stays_and_diag x _ (h0 x) j).2
  · exfalso
    obtain ⟨j, hj⟩ := xread_raw_apart x _ (h1 x) (x.2.1, x.2.2)
    exact hj (hk j)
  · exfalso
    obtain ⟨j, hj⟩ := quarter_raw_apart x _ (h2 x) (x.2.1, x.2.2)
    exact hj (hk j)
  · exact fun j => (weak_raw_stays_and_diag x _ (h3 x) j).2

/-- **In the one world, where meeting is one place and one context, a tree that keeps the carriers met never mixes
their sides.** For the one world's four instruments, and any rule by which two situations meet only at one context
and one place (the rule of one place and one context among them), every tree of the world whose meetings are held or
read, starting where the carriers meet and ending where they meet on every leaf, has carriers' maps that never take a
corner of the carriers to another. So it is never nearer than one to the flip on the first carrier. -/
theorem in_the_one_world_a_tree_that_keeps_the_carriers_met_never_mixes_their_sides
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = worldWeak s)
    (meets : Sit → Sit → Bool) (hm : ∀ x y, meets x y = true → x.2.1 = y.2.1 ∧ x.2.2 = y.2.2)
    {s : Fin 4 → Sit} (hs : meets (s 0) (s 1) = true)
    (t : TreeM (JAct4H (fun _ => Fin 4) meets) (jsem4H sem meets) s)
    (hl : ∀ l, meets (leafEndM t l 0) (leafEndM t l 1) = true) :
    (∀ q : Fin (leafNM t * 4), ∀ c c' : Fin 2 × Fin 2, c ≠ c' → carrierKH t q c c' = 0) ∧
    ∀ δ : ℝ, δ < 1 → ¬ NearR δ t (APFTarget.kron flipX 1) := by
  have hpos : ∀ x y : Sit, meets x y = true → (x.2.1, x.2.2) = (y.2.1, y.2.2) := fun x y h => by
    rw [(hm x y h).1, (hm x y h).2]
  have hn : ∀ x (a : Fin 4), 0 < (sem x a).n := fun x a =>
    lt_of_lt_of_le (by norm_num) (APFSib.HoldWorldThm.the_one_worlds_instruments_have_two_branches sem h0 h1 h2 h3 x a)
  have hesc := the_one_worlds_instruments_force_no_place sem h0 h1 h2 h3
  have hdiag := the_one_worlds_keeping_instruments_are_diagonal sem h0 h1 h2 h3
  refine ⟨fun q => kept_together_carriers_maps sem meets (fun x : Sit => (x.2.1, x.2.2)) hn hesc hdiag t
      (hpos _ _ hs) (fun l => hpos _ _ (hl l)) q,
    fun δ hδ => kept_together_misses_the_flip sem meets (fun x : Sit => (x.2.1, x.2.2)) hn hesc hdiag t
      (hpos _ _ hs) (fun l => hpos _ _ (hl l)) δ hδ⟩

/-- **So, in the one world, the carriers' meeting cannot be the condition the one-carrier gates end in.** Under any
rule by which two situations meet only at one context and one place, no `Inv` that holds somewhere and holds only
where the carriers meet has one-carrier gate trees ending where it holds: the trees for the flip on the first carrier
are missing. The hypothesis `hleft` of the held world's approach where the carriers meet is never met in the one
world. -/
theorem in_the_one_world_no_condition_where_the_carriers_meet_carries_the_one_carrier_gates
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = worldWeak s)
    (meets : Sit → Sit → Bool) (hm : ∀ x y, meets x y = true → x.2.1 = y.2.1 ∧ x.2.2 = y.2.2)
    (Inv : (Fin 4 → Sit) → Prop) (hmeet : ∀ s, Inv s → meets (s 0) (s 1) = true) (s0 : Fin 4 → Sit) (hs0 : Inv s0) :
    ¬ (∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit, Inv s →
      ∃ t : TreeM (JAct4H (fun _ => Fin 4) meets) (jsem4H sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron V 1)) := by
  intro hleft
  have hX : flipXᴴ * flipX = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨t, _, he, hN⟩ := hleft flipX hX (1 / 2) (by norm_num) s0 hs0
  exact (in_the_one_world_a_tree_that_keeps_the_carriers_met_never_mixes_their_sides sem h0 h1 h2 h3 meets hm
    (hmeet s0 hs0) t (fun l => hmeet _ (he l))).2 (1 / 2) (by norm_num) hN

theorem oneWorldMeets_one_place (x y : Sit) (h : APFSib.ResRetry.oneWorldMeets x y = true) :
    x.2.1 = y.2.1 ∧ x.2.2 = y.2.2 := by
  simpa [APFSib.ResRetry.oneWorldMeets] using h

end TheOneWorld

end APFSib.TogetherThm

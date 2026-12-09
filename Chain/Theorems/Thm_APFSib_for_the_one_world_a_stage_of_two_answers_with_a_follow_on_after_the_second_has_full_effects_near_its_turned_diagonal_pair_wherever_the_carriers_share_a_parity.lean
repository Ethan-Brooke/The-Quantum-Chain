/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_for_the_one_world_a_stage_of_two_answers_with_a_follow_on_after_the_second_has_full_effects_near_its_turned_diagonal_pair_wherever_the_carriers_share_a_parity
title: For the one world, a stage of two answers with a follow-on after the second has full effects near its
 turned diagonal pair, wherever the carriers share a parity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 13:42 Pacific: "proceed", to this seat's line "Next I type the stage's full
 effect from a corner, with a follow-on after answer 1." This seat's rows 256 (corner_proj_entry_le), 257 (the
 register brought to a corner at carrier 0's parity), 260 (every product of the gates of the three held is
 approached; steer_mem; every unitary on the carriers beside one is such a product) and 261 (bindL,
 fullEff_bindL, and the passage from one start of helper 3 to two). The builder's rows 232 (near_rhoS), 247
 (cs_bound), 248 (the_register_reading), 249 (sumX_of_commuting, onWay2_comm_kronF, lift_labelled_leaves), 250
 (held3_reg, held3_c0, held3_c1, held3_of_fixed) and 258 (the_instrument_from_a_corner, the_target_at_a_corner).
 His MSG_358 (13:41) for the form the measurement clause is asked in.
status: PROVED. Items 1 to 3 for all instruments; item 4 of matrices alone; items 5 to 7 for every sem whose
 four instruments are the one world's, with the one world's rule of meeting. No hypothesis on CZ.
statement: in words. D_0 is the diagonal of cos θ and D_1 the diagonal of sin θ, on the carriers' corners.
 1. (fullEff_leaf, fullEff_raised_nought, fullEff_raised_succ) A leaf has full effect one at its own label and
    nought at any other. A labelled tree with every label raised by one has no full effect at the label nought,
    and at a raised label it has the tree's full effect at the label.
 2. (the_follow_ons_of_a_stage) For trees N from every situation there are follow-ons for two answers: after
    the first, full effect one at the label nought and nought at every raised label; after the second, nought
    at the label nought and N's full effect at each raised label.
 3. (two_labels_follow_ons_first, two_labels_follow_ons_second) A tree of two labels with follow-ons by label.
    At a label the first follow-on has in full and the second not at all, its full effect is the tree's at its
    first label. At a label the first follow-on has not at all, for any map X, it is the sum over the leaves
    of the second label of Kᴴ X K, and the sum over the leaves of Kᴴ (the second follow-on's full effect less
    X, at those leaves) K.
 4. (sum_bound16, a_map_on_the_carriers_passes_the_registers_corner, sandwich_past, sum_norm_one4) A complete
    family on the four numbers with a map of entries at most η set in each term sums to entries at most 16 η.
    Y beside one on the register, after the register's corner, is that corner after Y. A map between A after
    kY, between Pm, is the map between A, between Pm, between Y, where kY passes Pm as Y. The entries of one
    on the carriers have total size 4.
 5. (the first of the one world's) For every θ, every unitary Y on the carriers, each corner r, every ε above
    nought and every s where row 250's Inv holds: there are a tree t from s ending where Inv holds, readings f
    of the register that leave the other numbers where they were, and the readings' full effects G on the
    register, such that for every F on the carriers and each answer o, the sum over t's leaves of
    Kᴴ ((F beside 1) times G o) K, with the register's corner r on both sides, is at most ε Σ|F| from
    (Yᴴ D_o F D_o Y) beside 1 there, entry by entry.
 6. (the second) Given trees N of k labels from every situation: for the same data there is a tree R of k + 1
    labels from s such that, with the register's corner r on both sides and entry by entry, R's full effect at
    the label nought is at most 4 ε from (Yᴴ D_0 D_0 Y) beside 1; and for each label o of N, every F and every
    η not below nought, if N's full effect at o is at most η from F beside 1 wherever the carriers share a
    parity, then R's full effect at o raised is at most ε Σ|F| + 256 η from (Yᴴ D_1 F D_1 Y) beside 1.
 7. (the third, the stage) Given N, θ, a unitary Y and ε above nought, there are trees S of k + 1 labels from
    every situation such that from every s where the carriers share a parity, entry by entry on all four
    numbers with no corner asked: S's full effect at the label nought is at most ε from (Yᴴ D_0 D_0 Y) beside
    1; and under item 6's hypothesis on N, its full effect at o raised is at most ε Σ|F| + 65536 η from
    (Yᴴ D_1 F D_1 Y) beside 1.
note: The stage is: one or two x-readings of the register (row 257); then, by the corner they leave, a tree
 near "Y beside one, then the register's turn by nought or by Real.pi / 2, then the steered turn" (row 260 for
 the tree, row 258 for what the map does from that corner); then readings of the register (row 248); then a
 leaf labelled nought after the first answer, and N with its labels raised after the second (row 261). Item 7's
 conclusion is the form its own hypothesis asks of N, so a stage can be the follow-on of the stage before it.
 The register's turn at the second corner is the builder's; row 260's stageMap, with its flip, is not used.
 Not said: the induction on the number of answers; that a given measurement is reached by stages (which θ, Y
 and F to take); the measurement clause (item 7 of way 1); the assembly (item 8). The 4, 16, 256 and 65536 are
 what the bounds give, not the least. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_labelled_tree_with_follow_ons_by_label_sums_them_through_its_leaves_and_a_map_good_from_every_start_of_helper_3_with_the_register_at_a_corner_is_good_between_that_corner
import Theorems.Thm_APFSib_for_the_one_world_CZ_of_the_two_carriers_and_so_every_unitary_on_the_carriers_beside_one_on_the_register_and_the_stages_map_are_approached_on_the_three_held
import Theorems.Thm_APFSib_for_the_one_world_one_or_two_x_readings_bring_a_number_to_a_corner_at_a_place_of_a_named_parity_so_follow_ons_good_from_each_corner_give_a_full_effect_good_from_every_vector
import Theorems.Thm_APFOne_from_the_register_at_either_corner_and_any_start_of_helper_3_the_diagonal_pairs_instrument_holds_for_the_one_world_so_a_second_instrument_needs_only_the_register_read

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.LabelTree APFSib.LabelBind
  APFOne.Chain APFOne.Split APFOne.Steer

namespace APFSib.StageThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ
local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "kr" => APFTarget.kron

section Generic

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {B : J → Type} {isem : ∀ s, B s → InstM ι J} {k : ℕ}

theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem fullEff_leaf (s : J) (a o : Fin k) :
    fullEff (LTreeM.leaf (B := B) (isem := isem) s a) o = if a = o then 1 else 0 := rfl

/-- A labelled tree with every label raised by one has no full effect at the label nought. -/
theorem fullEff_raised_nought {s : J} (T : LTreeM B isem k s) :
    fullEff (bindL T (fun a s' => LTreeM.leaf s' (Fin.succ a))) (0 : Fin (k + 1)) = 0 := by
  rw [APFSib.LabelBindThm.fullEff_bindL]
  refine Finset.sum_eq_zero (fun l _ => ?_)
  rw [fullEff_leaf, if_neg (Fin.succ_ne_zero _), Matrix.mul_zero, Matrix.zero_mul]

/-- A labelled tree with every label raised by one has, at a raised label, the tree's full effect at the label. -/
theorem fullEff_raised_succ {s : J} (T : LTreeM B isem k s) (o : Fin k) :
    fullEff (bindL T (fun a s' => LTreeM.leaf s' (Fin.succ a))) (Fin.succ o) = fullEff T o := by
  rw [APFSib.LabelBindThm.fullEff_bindL, APFSib.LabelTreeThm.fullEff_leaves]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [fullEff_leaf]
  by_cases h : labelOf T l = o
  · rw [if_pos (congrArg Fin.succ h), if_pos h, Matrix.mul_one]
  · rw [if_neg (fun h' => h (Fin.succ_injective _ h')), if_neg h, Matrix.mul_zero, Matrix.zero_mul]

/-- **The follow-ons of a stage.** After the first answer, a leaf with the label nought; after the second, the
tree `N` with every label raised by one. -/
theorem the_follow_ons_of_a_stage (N : ∀ s', LTreeM B isem k s') :
    ∃ g : Fin 2 → ∀ s', LTreeM B isem (k + 1) s',
      (∀ s', fullEff (g 0 s') 0 = 1) ∧ (∀ s', fullEff (g 1 s') 0 = 0) ∧
      (∀ s' (o : Fin k), fullEff (g 0 s') (Fin.succ o) = 0) ∧
      (∀ s' (o : Fin k), fullEff (g 1 s') (Fin.succ o) = fullEff (N s') o) := by
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  refine ⟨fun a s' => if a = 0 then LTreeM.leaf s' 0 else bindL (N s') (fun a' s'' => LTreeM.leaf s'' (Fin.succ a')),
    fun s' => ?_, fun s' => ?_, fun s' o => ?_, fun s' o => ?_⟩
  · simp only [if_true, fullEff_leaf]
  · simp only [h10, if_false, fullEff_raised_nought]
  · simp only [if_true, fullEff_leaf]
    exact if_neg (Fin.succ_ne_zero o).symm
  · simp only [h10, if_false, fullEff_raised_succ]

/-- **A tree of two labels with follow-ons by label, at a label the first follow-on has in full and the second
not at all:** the tree's full effect at its first label. -/
theorem two_labels_follow_ons_first {m : ℕ} {s : J} (T : LTreeM B isem 2 s)
    (g : Fin 2 → ∀ s', LTreeM B isem m s') (o : Fin m)
    (h0 : ∀ s', fullEff (g 0 s') o = 1) (h1 : ∀ s', fullEff (g 1 s') o = 0) :
    fullEff (bindL T g) o = fullEff T 0 := by
  rw [APFSib.LabelBindThm.fullEff_bindL, APFSib.LabelTreeThm.fullEff_leaves]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rcases fin2_cases (labelOf T l) with h | h
  · rw [h, h0, if_pos rfl, Matrix.mul_one]
  · rw [h, h1, if_neg (by decide), Matrix.mul_zero, Matrix.zero_mul]

/-- **The same at a label the first follow-on has not at all:** for any map `X`, the sum over the leaves of the
second label of the leaf map's adjoint, `X` and the leaf map, and the sum over the leaves of the leaf map's
adjoint, what the second follow-on's full effect differs from `X` by, and the leaf map. -/
theorem two_labels_follow_ons_second {m : ℕ} {s : J} (T : LTreeM B isem 2 s)
    (g : Fin 2 → ∀ s', LTreeM B isem m s') (o : Fin m) (X : Matrix ι ι ℂ)
    (h0 : ∀ s', fullEff (g 0 s') o = 0) :
    fullEff (bindL T g) o =
      (∑ l, if labelOf T l = 1 then (leafKM (bare T) l)ᴴ * X * leafKM (bare T) l else 0) +
        ∑ l, (leafKM (bare T) l)ᴴ *
          (if labelOf T l = 1 then fullEff (g 1 (leafEndM (bare T) l)) o - X else 0) * leafKM (bare T) l := by
  rw [APFSib.LabelBindThm.fullEff_bindL, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rcases fin2_cases (labelOf T l) with h | h
  · rw [h, h0, if_neg (by decide), if_neg (by decide), Matrix.mul_zero, Matrix.zero_mul, add_zero]
  · rw [h, if_pos rfl, if_pos rfl, Matrix.mul_sub, Matrix.sub_mul, add_sub_cancel]

end Generic

section Matrices

/-- A complete family on the four numbers, with a map of entries at most `η` set in each term, sums to a map of
entries at most `16 η`. -/
theorem sum_bound16 {κ : Type} [Fintype κ] (K : κ → Matrix W4 W4 ℂ) (hK : ∑ l, (K l)ᴴ * K l = 1)
    (N : κ → Matrix W4 W4 ℂ) (η : ℝ) (hη : 0 ≤ η) (hN : ∀ l p p', ‖N l p p'‖ ≤ η) (p q : W4) :
    ‖(∑ l, (K l)ᴴ * N l * K l) p q‖ ≤ 16 * η := by
  have h := APFOne.InstrThm.cs_bound K hK N η hη hN (1 : Matrix W4 W4 ℂ) p q
  have hc : (Fintype.card W4 : ℝ) = 16 := by
    show (Fintype.card ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : ℝ) = 16
    simp only [Fintype.card_prod, Fintype.card_fin]
    norm_num
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_apply_eq, Complex.one_re]
    at h
  rw [hc] at h
  linarith

/-- A map on the carriers, beside one on the register, passes the register's corner. -/
theorem a_map_on_the_carriers_passes_the_registers_corner (Y : M4) (r : Fin 2) :
    kr Y (1 : M2') *
        (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = r then (1 : ℂ) else 0) =
      (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = r then (1 : ℂ) else 0) * Y := by
  ext ⟨x1, x2⟩ c
  have hL : (kr Y (1 : M2') *
      (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = r then (1 : ℂ) else 0)) (x1, x2) c =
      Y x1 c * (if x2 = r then 1 else 0) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ((c, r) : W8)]
    · simp [APFTarget.kron, Matrix.one_apply]
    · intro y _ hy
      have hn : ¬ (y.1 = c ∧ y.2 = r) := fun h => hy (Prod.ext h.1 h.2)
      simp [hn]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hR : ((Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = r then (1 : ℂ) else 0) * Y)
      (x1, x2) c = Y x1 c * (if x2 = r then 1 else 0) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single x1]
    · by_cases h : x2 = r <;> simp [h]
    · intro d _ hd
      have hn : ¬ (x1 = d ∧ x2 = r) := fun h => hd h.1.symm
      simp [hn]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hL, hR]

/-- Where `kY` passes `Pm` as `Y`, a map between `A` after `kY`, between `Pm`, is the map between `A`, between
`Pm`, between `Y`. -/
theorem sandwich_past {X C : Type} [Fintype X] [Fintype C] (Pm : Matrix X C ℂ) (A Z kY : Matrix X X ℂ)
    (Y : Matrix C C ℂ) (hk : kY * Pm = Pm * Y) :
    Pmᴴ * ((A * kY)ᴴ * Z * (A * kY)) * Pm = Yᴴ * (Pmᴴ * (Aᴴ * Z * A) * Pm) * Y := by
  have hk' : Pmᴴ * kYᴴ = Yᴴ * Pmᴴ := by
    rw [← Matrix.conjTranspose_mul, hk, Matrix.conjTranspose_mul]
  calc Pmᴴ * ((A * kY)ᴴ * Z * (A * kY)) * Pm
      = (Pmᴴ * kYᴴ) * (Aᴴ * Z * A) * (kY * Pm) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Yᴴ * (Pmᴴ * (Aᴴ * Z * A) * Pm) * Y := by
        rw [hk, hk']
        simp only [Matrix.mul_assoc]

theorem sum_norm_one4 : ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2, ‖(1 : M4) a b‖ = 4 := by
  have h : ∀ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2, ‖(1 : M4) a b‖ = 1 := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  norm_num

end Matrices

section TheOneWorld

open APFOne.Parity APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFSib.ResRetry APFSib.HeldGates

/-- **For the one world, from the register at a corner: a tree near the stage's map, then readings of the
register.** -/
theorem for_the_one_world_from_the_register_at_a_corner_a_tree_near_the_stages_map_then_the_register_read
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (θ : Fin 2 × Fin 2 → ℝ) (Y : M4) (hY : Yᴴ * Y = 1) (r : Fin 2) (ε : ℝ) (hε : 0 < ε) (s : Fin 4 → Sit)
    (hs : par (s 1).2.2 = par (s 0).2.2 ∧ par (s 2).2.2 = par (s 0).2.2) :
    ∃ (t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s)
      (f : ∀ s' : Fin 4 → Sit, LTreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) 2 s')
      (G : (Fin 4 → Sit) → Fin 2 → M2'),
      EndsIn (fun e : Fin 4 → Sit => par (e 1).2.2 = par (e 0).2.2 ∧ par (e 2).2.2 = par (e 0).2.2) t ∧
      (∀ s' o, fullEff (f s') o = onWay4 2 (G s' o)) ∧
      (∀ s' l, ∃ M : M2', leafKM (bare (f s')) l = onWay4 2 M) ∧
      (∀ s' l i', i' ≠ 2 → leafEndM (bare (f s')) l i' = s' i') ∧
      ∀ (F : M4) (o : Fin 2) (p q : W4),
        ‖(onWay4 2 (Matrix.single r r (1 : ℂ)) *
            ((∑ l, (leafKM t l)ᴴ * (kr F (1 : M4) * onWay4 2 (G (leafEndM t l) o)) * leafKM t l) -
              kr (Yᴴ * ((Matrix.diagonal fun c => if o = 0 then ((Real.cos (θ c) : ℝ) : ℂ)
                  else ((Real.sin (θ c) : ℝ) : ℂ)) * F *
                (Matrix.diagonal fun c => if o = 0 then ((Real.cos (θ c) : ℝ) : ℂ)
                  else ((Real.sin (θ c) : ℝ) : ℂ))) * Y) (1 : M4)) *
            onWay4 2 (Matrix.single r r (1 : ℂ))) p q‖ ≤ ε * ∑ a, ∑ b, ‖F a b‖ := by
  have hc := fun s b => APFSib.ResWorldThm.jsem4_complete sem oneWorldMeets s b
  have hQ : steer θ * regTurn (if r = 0 then 0 else Real.pi / 2) * kr Y (1 : M2') ∈
      Submonoid.closure heldGates :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (APFSib.CarrierGatesThm.steer_mem θ)
      (Submonoid.subset_closure (Or.inr (Or.inr (Or.inl ⟨ryM _, APFOne.SteerThm.ryM_unitary _, rfl⟩)))))
      (APFSib.CarrierGatesThm.every_unitary_on_the_carriers_beside_one_is_a_product_of_the_gates Y hY)
  obtain ⟨t, -, hends, hnear⟩ :=
    (APFSib.CarrierGatesThm.for_the_one_world_every_product_of_the_gates_of_the_three_held_is_approached
      sem h0 h1 h2
      (fun e => par (e 1).2.2 = par (e 0).2.2 ∧ par (e 2).2.2 = par (e 0).2.2)
      (fun _ h => h.2) (fun _ h => h.2.trans h.1.symm)
      (fun s e h he => APFOne.HeldParityThm.held3_of_fixed s e he h)
      (fun s y hy h => APFOne.HeldParityThm.held3_c0 s y hy h)
      (fun s y hy h => APFOne.HeldParityThm.held3_c1 s y hy h)
      (fun s y hy h => APFOne.HeldParityThm.held3_reg s y hy h)
      _ hQ).2 (ε / 32) (by positivity) s hs
  have ht : ∀ (w : Fin 2 → ℂ) (ρ : Matrix W8 W8 ℂ) (i i' : W8),
      ‖(chanS split3 t w ρ - ((wtF w : ℝ) : ℂ) •
          ((steer θ * regTurn (if r = 0 then 0 else Real.pi / 2) * kr Y (1 : M2')) * ρ *
            (steer θ * regTurn (if r = 0 then 0 else Real.pi / 2) * kr Y (1 : M2'))ᴴ) : Matrix W8 W8 ℂ) i i'‖ ≤
        ε / 8 * wtF w * ∑ a, ∑ b, ‖ρ a b‖ := by
    intro w ρ i i'
    refine (APFOne.SplitThm.near_rhoS split3 t _ (ε / 32) (by positivity) hnear w ρ i i').trans (le_of_eq ?_)
    ring
  have hf : ∀ s' : Fin 4 → Sit,
      ∃ T : LTreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) 2 s',
      ∃ Gs : Fin 2 → M2', (∀ o, fullEff T o = onWay4 2 (Gs o)) ∧
        (∀ o a b, ‖(Gs o - Matrix.single o o (1 : ℂ)) a b‖ ≤ ε / 128) ∧
        (∀ l, ∃ M : M2', leafKM (bare T) l = onWay4 2 M) ∧
        (∀ l i', i' ≠ 2 → leafEndM (bare T) l i' = s' i') := by
    intro s'
    obtain ⟨L, hL⟩ := APFOne.InstrOneWorldThm.the_register_reading sem h0 h1 h2 h3 (s' 2) (ε / 128)
      (by positivity)
    obtain ⟨T, hT, hTl, hTe⟩ := APFOne.InstrLeavesThm.lift_labelled_leaves sem oneWorldMeets 2 L s' rfl
    exact ⟨T, fun o => eff (APFSib.Measure.yesAt o L), hT, hL, hTl, hTe⟩
  choose f G hfG hGn hfl hfe using hf
  refine ⟨t, f, G, hends, hfG, hfl, hfe, fun F o p q => ?_⟩
  have key := APFSib.LabelBindThm.a_map_good_from_every_start_of_helper_3_is_good_between_the_registers_corner
    (∑ l, (leafKM t l)ᴴ * (kr F (1 : M4) * onWay4 2 (G (leafEndM t l) o)) * leafKM t l)
    (Yᴴ * ((Matrix.diagonal fun c => if o = 0 then ((Real.cos (θ c) : ℝ) : ℂ)
        else ((Real.sin (θ c) : ℝ) : ℂ)) * F *
      (Matrix.diagonal fun c => if o = 0 then ((Real.cos (θ c) : ℝ) : ℂ)
        else ((Real.sin (θ c) : ℝ) : ℂ))) * Y) r (ε / 4 * ∑ a, ∑ b, ‖F a b‖)
    (fun w c c' => by
      have h := APFOne.InstrCornerThm.the_instrument_from_a_corner hc t
        (steer θ * regTurn (if r = 0 then 0 else Real.pi / 2) * kr Y (1 : M2')) (ε / 8) ht G (ε / 128)
        (by positivity) o (fun s' a b => hGn s' o a b) F r w c c'
      rw [sandwich_past _ _ _ _ Y (a_map_on_the_carriers_passes_the_registers_corner Y r),
        APFOne.InstrCornerThm.the_target_at_a_corner θ F o r] at h
      refine h.trans (le_of_eq ?_)
      ring) p q
  refine key.trans (le_of_eq ?_)
  ring

/-- **For the one world, a stage from the register at a corner, with a follow-on after the second answer.** -/
theorem for_the_one_world_a_stage_from_the_register_at_a_corner_with_a_follow_on_after_the_second_answer
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    {k : ℕ}
    (N : ∀ s' : Fin 4 → Sit, LTreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) k s')
    (θ : Fin 2 × Fin 2 → ℝ) (Y : M4) (hY : Yᴴ * Y = 1) (r : Fin 2) (ε : ℝ) (hε : 0 < ε) (s : Fin 4 → Sit)
    (hs : par (s 1).2.2 = par (s 0).2.2 ∧ par (s 2).2.2 = par (s 0).2.2) :
    ∃ R : LTreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) (k + 1) s,
      (∀ p q : W4, ‖(onWay4 2 (Matrix.single r r (1 : ℂ)) *
          (fullEff R 0 - kr (Yᴴ * ((Matrix.diagonal fun c => ((Real.cos (θ c) : ℝ) : ℂ)) *
            (Matrix.diagonal fun c => ((Real.cos (θ c) : ℝ) : ℂ))) * Y) (1 : M4)) *
          onWay4 2 (Matrix.single r r (1 : ℂ))) p q‖ ≤ 4 * ε) ∧
      ∀ (o : Fin k) (F : M4) (η : ℝ), 0 ≤ η →
        (∀ s' : Fin 4 → Sit, par (s' 1).2.2 = par (s' 0).2.2 →
          ∀ p q : W4, ‖(fullEff (N s') o - kr F (1 : M4)) p q‖ ≤ η) →
        ∀ p q : W4, ‖(onWay4 2 (Matrix.single r r (1 : ℂ)) *
          (fullEff R (Fin.succ o) - kr (Yᴴ * ((Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ)) * F *
            (Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ))) * Y) (1 : M4)) *
          onWay4 2 (Matrix.single r r (1 : ℂ))) p q‖ ≤ ε * (∑ a, ∑ b, ‖F a b‖) + 256 * η := by
  obtain ⟨t, f, G, hends, hfG, hfl, hfe, hA⟩ :=
    for_the_one_world_from_the_register_at_a_corner_a_tree_near_the_stages_map_then_the_register_read
      sem h0 h1 h2 h3 θ Y hY r ε hε s hs
  have hc := fun s b => APFSib.ResWorldThm.jsem4_complete sem oneWorldMeets s b
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  obtain ⟨g, hg00, hg10, hg0s, hg1s⟩ := the_follow_ons_of_a_stage N
  refine ⟨graftL t (fun s' => bindL (f s') g), fun p q => ?_, fun o F η hη hN p q => ?_⟩
  · have he : fullEff (graftL t fun s' => bindL (f s') g) 0 =
        ∑ l, (leafKM t l)ᴴ * (kr (1 : M4) (1 : M4) * onWay4 2 (G (leafEndM t l) 0)) * leafKM t l := by
      rw [APFSib.LabelTreeThm.fullEff_graft]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [two_labels_follow_ons_first (f (leafEndM t l)) g 0 hg00 hg10, hfG,
        APFSib.ResWorldThm.kron_one_oneG, Matrix.one_mul]
    have h := hA 1 0 p q
    simp only [if_true, Matrix.mul_one] at h
    rw [sum_norm_one4] at h
    rw [he]
    linarith
  · have hin : ∀ (l : Fin (leafNM t)) (p q : W4),
        ‖(∑ l', (leafKM (bare (f (leafEndM t l))) l')ᴴ *
            (if labelOf (f (leafEndM t l)) l' = 1 then
              fullEff (g 1 (leafEndM (bare (f (leafEndM t l))) l')) (Fin.succ o) - kr F (1 : M4) else 0) *
            leafKM (bare (f (leafEndM t l))) l') p q‖ ≤ 16 * η := by
      intro l p q
      refine sum_bound16 (fun l' => leafKM (bare (f (leafEndM t l))) l')
        (APFSib.ResWorldThm.leaves_sum_oneM hc (bare (f (leafEndM t l)))) _ η hη (fun l' a b => ?_) p q
      by_cases hl : labelOf (f (leafEndM t l)) l' = 1
      · simp only [if_pos hl, hg1s]
        refine hN _ ?_ a b
        rw [hfe (leafEndM t l) l' 1 (by decide), hfe (leafEndM t l) l' 0 (by decide)]
        exact (hends l).1
      · simp only [if_neg hl, Matrix.zero_apply, norm_zero]
        exact hη
    have he : fullEff (graftL t fun s' => bindL (f s') g) (Fin.succ o) =
        (∑ l, (leafKM t l)ᴴ * (kr F (1 : M4) * onWay4 2 (G (leafEndM t l) 1)) * leafKM t l) +
          ∑ l, (leafKM t l)ᴴ * (∑ l', (leafKM (bare (f (leafEndM t l))) l')ᴴ *
            (if labelOf (f (leafEndM t l)) l' = 1 then
              fullEff (g 1 (leafEndM (bare (f (leafEndM t l))) l')) (Fin.succ o) - kr F (1 : M4) else 0) *
            leafKM (bare (f (leafEndM t l))) l') * leafKM t l := by
      rw [APFSib.LabelTreeThm.fullEff_graft, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [two_labels_follow_ons_second (f (leafEndM t l)) g (Fin.succ o) (kr F (1 : M4))
        (fun s' => hg0s s' o), APFOne.InstrLeavesThm.sumX_of_commuting, hfG, Matrix.mul_add, Matrix.add_mul]
      intro l'
      obtain ⟨M, hM⟩ := hfl (leafEndM t l) l'
      rw [hM, APFSib.LabelTreeThm.onWay4_ct, APFOne.InstrLeavesThm.onWay2_comm_kronF]
    have hout := fun p q => sum_bound16 (fun l => leafKM t l) (APFSib.ResWorldThm.leaves_sum_oneM hc t) _
      (16 * η) (by positivity) hin p q
    have h := hA F 1 p q
    simp only [h10, if_false] at h
    have h2 := APFSib.ReadResetThm.corner_proj_entry_le 2 r _ (16 * (16 * η)) hout (by positivity) p q
    rw [he, add_sub_right_comm, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    refine (norm_add_le _ _).trans ?_
    linarith

/-- **For the one world, a stage of two answers with a follow-on after the second,** from every situation where
the carriers share a parity. -/
theorem for_the_one_world_a_stage_of_two_answers_with_a_follow_on_after_the_second_wherever_the_carriers_share_a_parity
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    {k : ℕ}
    (N : ∀ s' : Fin 4 → Sit, LTreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) k s')
    (θ : Fin 2 × Fin 2 → ℝ) (Y : M4) (hY : Yᴴ * Y = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : ∀ s : Fin 4 → Sit, LTreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) (k + 1) s,
      ∀ s : Fin 4 → Sit, par (s 1).2.2 = par (s 0).2.2 →
        (∀ p q : W4, ‖(fullEff (S s) 0 - kr (Yᴴ * ((Matrix.diagonal fun c => ((Real.cos (θ c) : ℝ) : ℂ)) *
            (Matrix.diagonal fun c => ((Real.cos (θ c) : ℝ) : ℂ))) * Y) (1 : M4)) p q‖ ≤ ε) ∧
        ∀ (o : Fin k) (F : M4) (η : ℝ), 0 ≤ η →
          (∀ s' : Fin 4 → Sit, par (s' 1).2.2 = par (s' 0).2.2 →
            ∀ p q : W4, ‖(fullEff (N s') o - kr F (1 : M4)) p q‖ ≤ η) →
          ∀ p q : W4, ‖(fullEff (S s) (Fin.succ o) -
            kr (Yᴴ * ((Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ)) * F *
              (Matrix.diagonal fun c => ((Real.sin (θ c) : ℝ) : ℂ))) * Y) (1 : M4)) p q‖ ≤
            ε * (∑ a, ∑ b, ‖F a b‖) + 65536 * η := by
  have hR : ∀ (b : Fin 2) (s' : Fin 4 → Sit)
      (_ : par (s' 1).2.2 = par (s' 0).2.2 ∧ par (s' 2).2.2 = par (s' 0).2.2), _ := fun b s' hs' =>
    for_the_one_world_a_stage_from_the_register_at_a_corner_with_a_follow_on_after_the_second_answer
      sem h0 h1 h2 h3 N θ Y hY b (ε / 1024) (by positivity) s' hs'
  choose R hR0 hRs using hR
  obtain ⟨f, hf⟩ : ∃ f : Fin 2 → ∀ s' : Fin 4 → Sit,
      LTreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) (k + 1) s',
      ∀ (b : Fin 2) (s' : Fin 4 → Sit)
        (h : par (s' 1).2.2 = par (s' 0).2.2 ∧ par (s' 2).2.2 = par (s' 0).2.2), f b s' = R b s' h := by
    classical
    exact ⟨fun b s' => if h : par (s' 1).2.2 = par (s' 0).2.2 ∧ par (s' 2).2.2 = par (s' 0).2.2 then R b s' h
      else LTreeM.leaf s' 0, fun b s' h => dif_pos h⟩
  have hT := fun s : Fin 4 → Sit =>
    APFSib.OneWorldReadResetThm.for_the_one_world_x_readings_bring_the_register_to_a_corner_at_carrier_0s_parity
      sem h1 oneWorldMeets f s
  choose S hS using hT
  have hInv : ∀ s s' : Fin 4 → Sit, par (s 1).2.2 = par (s 0).2.2 → (∀ i, i ≠ 2 → s' i = s i) →
      par (s' 2).2.2 = par (s 0).2.2 → par (s' 1).2.2 = par (s' 0).2.2 ∧ par (s' 2).2.2 = par (s' 0).2.2 := by
    intro s s' hs hs' hpar
    rw [hs' 1 (by decide), hs' 0 (by decide)]
    exact ⟨hs, hpar⟩
  refine ⟨S, fun s hs => ⟨fun p q => ?_, fun o F η hη hN p q => ?_⟩⟩
  · refine (hS s 0 _ (4 * (ε / 1024)) (by positivity) (fun b s' hs' hpar p q => ?_) p q).trans (le_of_eq ?_)
    · rw [hf b s' (hInv s s' hs hs' hpar)]
      exact hR0 b s' (hInv s s' hs hs' hpar) p q
    · ring
  · have hnF : 0 ≤ ∑ a, ∑ b, ‖F a b‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hES : 0 ≤ ε * ∑ a, ∑ b, ‖F a b‖ := mul_nonneg hε.le hnF
    refine (hS s (Fin.succ o) _ (ε / 1024 * (∑ a, ∑ b, ‖F a b‖) + 256 * η) (by positivity)
      (fun b s' hs' hpar p q => ?_) p q).trans ?_
    · rw [hf b s' (hInv s s' hs hs' hpar)]
      exact hRs b s' (hInv s s' hs hs' hpar) o F η hη hN p q
    · nlinarith [hES]

end TheOneWorld

end APFSib.StageThm

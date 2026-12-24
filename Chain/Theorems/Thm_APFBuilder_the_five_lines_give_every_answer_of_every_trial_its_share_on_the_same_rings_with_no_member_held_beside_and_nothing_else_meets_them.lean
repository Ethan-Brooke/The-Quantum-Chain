/-
name: APFBuilder_the_five_lines_give_every_answer_of_every_trial_its_share_on_the_same_rings_with_no_member_held_beside_and_nothing_else_meets_them
title: The five lines give every answer of every trial its share, on the same rings, with no member held beside, and nothing else meets them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 22 December 2026, on Sib 665 (20:25), section 2, item 3, which asks for a sentence on a member held beside and not asked; research, under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. spread: one vector can be spread over many answers, on the same rings, to any vectors with rational entries whose sizes together are its own.
 2. no_run_where_nothing_is_left: for any trial there is one on the same rings that leaves each answer the same, with no run to an answer that is left with nothing.
 3. evened_in_place: after any asking there is a later one, on the same rings, that leaves nothing, or one and the same thing, with as many of the second kind under each answer as its share.
 4. in_every_trial, the_trace_rule_in_every_trial: so by Sib's five lines each answer of every trial comes as often as its share. the_five_and_no_more: and only the shares meet them.
 5. beside_is_idle: that a member held beside and not asked is idle follows, and need not be asked. marks_in_every_trial: the same of marks that run each trial.
note: The room that Sib's proof takes from two further members is had here from the answers of the later asking. The five lines stay hypotheses, and `stays` is used once, of one later asking. That the installed sentences speak of a how often is a reading, and is not ruled. No probability rule is derived from the inputs. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_five_lines_on_how_often_an_answer_comes_each_set_beside_an_installed_sentence_give_the_trace_rule_where_two_idle_members_can_be_held_beside
import Definitions.Def_APFSib_FiveLinesOnHowOftenAnAnswerComesFourOfOneTrialAndOneThatSetsTwoTrialsSideBySide

set_option autoImplicit false

namespace APFBuilder.InPlace

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant APFSib.ClosingOnTheOccupant

open scoped ComplexOrder Topology

variable {k j : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- **One vector spread over many answers.** Whatever vectors are wanted, one to each answer, if their sizes together are the size of the one given, there is an asking on the same rings that
leaves them. No second member is held beside: the answers themselves give the room. -/
theorem spread {g : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (a : Fin g → ℂ) (b : ι → Fin g → ℂ) (ra : ∀ i, a i ∈ ratParts) (rb : ∀ x i, b x i ∈ ratParts)
    (long : star a ⬝ᵥ a = ∑ x, star (b x) ⬝ᵥ b x) :
    ∃ K : ι → Matrix (Fin g) (Fin g) ℂ, (∀ x, Rational (K x)) ∧ ∑ x, (K x)ᴴ * K x = 1 ∧ ∀ x, K x *ᵥ a = b x := by
  classical
  let e : Fin g × ι ≃ Fin (g * Fintype.card ι) := (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin ι)).trans finProdFinEquiv
  let A : Fin (g * Fintype.card ι) → ℂ := fun r => if (e.symm r).2 = i₀ then a (e.symm r).1 else 0
  let B : Fin (g * Fintype.card ι) → ℂ := fun r => b (e.symm r).2 (e.symm r).1
  have lA : star A ⬝ᵥ A = star a ⬝ᵥ a := by
    rw [dotProduct, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.star_apply, A, Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single i₀ (fun x _ hx => by rw [if_neg hx, mul_zero]) (by simp), if_pos rfl]
  have lB : star B ⬝ᵥ B = ∑ x, star (b x) ⬝ᵥ b x := by
    rw [dotProduct, ← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.star_apply, B, Equiv.symm_apply_apply]
  obtain ⟨W, hW, hAB, -, rW⟩ := carried_across A B 0 (by rw [lA, lB, long]) (by simp)
    (fun r => by simp only [A]; split_ifs; exacts [ra _, ratParts.zero_mem]) fun r => rb _ _
  refine ⟨fun x => Matrix.of fun i l => W (e (i, x)) (e (l, i₀)), fun x i l => rW _ _, ?_, fun x => funext fun i => ?_⟩
  · ext i l
    have h := congrFun (congrFun hW (e (i, i₀))) (e (l, i₀))
    rw [mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm, one_apply] at h
    rw [Matrix.sum_apply, one_apply]
    simp only [mul_apply, conjTranspose_apply, of_apply] at h ⊢
    rw [h]; simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true]
  · have h := congrFun hAB (e (i, x))
    rw [mulVec, dotProduct, ← Equiv.sum_comp e, Fintype.sum_prod_type] at h
    simp only [A, B, Equiv.symm_apply_apply] at h
    rw [mulVec, dotProduct, ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single i₀ (fun y _ hy => by rw [if_neg hy, mul_zero]) (by simp), if_pos rfl]; rfl

theorem number_rational {g : ℕ} (Z : List (Outs g)) (i : Fin g) : famNum Z i ∈ ratParts := by
  obtain ⟨x, hx⟩ := a_familys_number_is_whole Z i
  rw [hx]; exact ⟨(x.re : ℚ), (x.im : ℚ), by simp, by simp⟩

theorem over_rational (L : ℕ) : ((L : ℂ)⁻¹) ∈ ratParts :=
  ⟨(L : ℚ)⁻¹, 0, by rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]; push_cast; rfl, by rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]; simp⟩

theorem left_rational {g : ℕ} (P : Prep g) (L : ℕ) (S : Branch g) (i : Fin g) : (does L S *ᵥ famNum P.1) i ∈ ratParts := by
  rw [does, smul_mulVec, ← endsAfter_num, Pi.smul_apply, smul_eq_mul]
  exact ratParts.mul_mem (over_rational L) (number_rational _ _)

include heps hT in
/-- What the answers leave has, all together, the size of what was prepared. -/
theorem sizes_together {g : ℕ} (P : Prep g) (M : Full eps (T g) k) :
    star (famNum P.1) ⬝ᵥ famNum P.1 = ∑ z, star (does M.L (M.S z) *ᵥ famNum P.1) ⬝ᵥ (does M.L (M.S z) *ᵥ famNum P.1) := by
  have r := (all_iff eps heps (T g) (hT g) M.L M.hL M.S).1 M.all
  have e : ∀ z, star (does M.L (M.S z) *ᵥ famNum P.1) ⬝ᵥ (does M.L (M.S z) *ᵥ famNum P.1) = star (famNum P.1) ⬝ᵥ (((does M.L (M.S z))ᴴ * does M.L (M.S z)) *ᵥ famNum P.1) := fun z => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  simp only [e]; rw [← dotProduct_sum, ← sum_mulVec, r, one_mulVec]

include heps hT in
/-- **An answer that is left with nothing needs no run.** For any preparation and any asking there is an asking on the same rings that leaves every answer what it had, and in which no run at
all leads to the answers that were left with nothing. -/
theorem no_run_where_nothing_is_left {g : ℕ} (P : Prep g) (M : Full eps (T g) k) : ∃ N : Full eps (T g) k,
    (∀ z, does M.L (M.S z) *ᵥ famNum P.1 = 0 → N.S z = []) ∧ ∀ z, does M.L (M.S z) *ᵥ famNum P.1 = does N.L (N.S z) *ᵥ famNum P.1 := by
  classical
  let v : Fin k → Fin g → ℂ := fun z => does M.L (M.S z) *ᵥ famNum P.1
  have all := sizes_together eps heps T hT P M
  obtain ⟨z₀, hz₀⟩ : ∃ z, v z ≠ 0 := by
    by_contra h
    have h : ∀ z, v z = 0 := fun z => by_contra fun c => h ⟨z, c⟩
    refine P.2 (dotProduct_star_self_eq_zero.1 (all.trans (Finset.sum_eq_zero fun z _ => ?_)))
    show star (v z) ⬝ᵥ v z = 0
    rw [h z]; simp
  have sub : ∀ {A : Type} [AddCommMonoid A] (f : Fin k → A), (∀ z, v z = 0 → f z = 0) → ∑ z, f z = ∑ z : {z // v z ≠ 0}, f z.1 := fun f h => by
    rw [← Finset.sum_subtype (Finset.univ.filter fun z => v z ≠ 0) (by simp) f, Finset.sum_filter_of_ne (p := fun z => v z ≠ 0) fun z _ n e => n (h z e)]
  obtain ⟨K, rK, sK, vK⟩ := spread (ι := {z // v z ≠ 0}) ⟨z₀, hz₀⟩ (famNum P.1) (fun z => v z.1) (number_rational _) (fun z i => left_rational P _ _ i)
    (all.trans (sub (fun z => star (v z) ⬝ᵥ v z) fun z e => by simp only [e]; simp))
  let K' : Fin k → Matrix (Fin g) (Fin g) ℂ := fun z => if h : v z ≠ 0 then K ⟨z, h⟩ else 0
  have live : ∀ z : {z // v z ≠ 0}, K' z.1 = K z := fun z => dif_pos z.2
  have dead : ∀ z, v z = 0 → K' z = 0 := fun z h => dif_neg fun c => c h
  obtain ⟨L, hL, S, hS⟩ := branches_that_do K' fun z => by
    by_cases h : v z = 0
    · rw [dead z h]; exact fun _ _ => ratParts.zero_mem
    · rw [live ⟨z, h⟩]; exact rK _
  have d : ∀ z, does L (if v z = 0 then [] else S z) = K' z := fun z => by
    by_cases h : v z = 0
    · rw [if_pos h, dead z h, does]; simp [runNum]
    · rw [if_neg h, hS]
  refine ⟨⟨L, fun z => if v z = 0 then [] else S z, hL, (all_iff eps heps (T g) (hT g) L hL _).2 ?_⟩, fun z h => if_pos h, fun z => ?_⟩
  · simp only [d]
    rw [sub (fun z => (K' z)ᴴ * K' z) fun z h => by simp only [dead z h]; simp]
    simp only [live]; exact sK
  · show v z = does L (if v z = 0 then [] else S z) *ᵥ famNum P.1
    rw [d]
    by_cases h : v z = 0
    · rw [dead z h, h, zero_mulVec]
    · rw [live ⟨z, h⟩, vK]

include heps hT in
/-- **Evened out in place.** When an answer has come, ask once more, on the same rings. Every answer of the two together is then left with nothing, or with one and the same thing, and each first
answer has as many of the second kind under it as its share says. -/
theorem evened_in_place {g : ℕ} (P : Prep g) (M : Full eps (T g) k) : ∃ j : ℕ, ∃ R : Later eps (T g) k j, ∃ live : Fin k → Finset (Fin j), ∃ c : ℕ, ∃ u : Fin g → ℂ,
    1 ≤ c ∧ u ≠ 0 ∧ (∀ o, M.of eps (T g) P o = ((live o).card : ℝ) / c) ∧
      ∀ o x, does R.L (R.S o x) *ᵥ (does M.L (M.S o) *ᵥ famNum P.1) = if x ∈ live o then u else 0 := by
  classical
  have whole : ∀ Z : List (Outs g), ∃ s : ℕ, star (famNum Z) ⬝ᵥ famNum Z = (s : ℂ) := fun Z => by
    choose f hf using a_familys_number_is_whole Z
    refine ⟨∑ i, (f i).norm.toNat, ?_⟩
    rw [show famNum Z = fun i => (f i).toComplex from funext hf, dotProduct]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, ← GaussianInt.intCast_real_norm]
    have := Int.toNat_of_nonneg (GaussianInt.norm_nonneg (f i))
    push_cast; rw [← Int.cast_natCast (R := ℂ), this]
  obtain ⟨s, hs⟩ := whole P.1
  choose h hh using fun o => whole (endsAfter (M.S o) P.1)
  have s0 : (s : ℂ) ≠ 0 := by rw [← hs]; exact fun z => P.2 (dotProduct_star_self_eq_zero.1 z)
  have s1 : 1 ≤ s := Nat.one_le_iff_ne_zero.2 fun z => s0 (by rw [z, Nat.cast_zero])
  have L0 : (M.L : ℂ) ≠ 0 := by have := M.hL; exact_mod_cast (show M.L ≠ 0 by omega)
  let v : Fin k → Fin g → ℂ := fun o => does M.L (M.S o) *ᵥ famNum P.1
  have size : ∀ o, star (v o) ⬝ᵥ v o = ((M.L : ℂ)⁻¹) ^ 2 * h o := fun o => by
    show star (does M.L (M.S o) *ᵥ famNum P.1) ⬝ᵥ (does M.L (M.S o) *ᵥ famNum P.1) = _
    rw [does, smul_mulVec, ← endsAfter_num, star_smul, smul_dotProduct, dotProduct_smul, hh, star_inv₀, Complex.star_def, Complex.conj_natCast, smul_eq_mul, smul_eq_mul]; ring
  let q : ℕ := M.L * s
  let u : Fin g → ℂ := ((q : ℂ)⁻¹) • famNum P.1
  have q0 : (q : ℂ) ≠ 0 := by simp only [q]; push_cast; exact mul_ne_zero L0 s0
  have usize : star u ⬝ᵥ u = ((q : ℂ)⁻¹) ^ 2 * s := by
    simp only [u]
    rw [star_smul, smul_dotProduct, dotProduct_smul, hs, star_inv₀, Complex.star_def, Complex.conj_natCast, smul_eq_mul, smul_eq_mul]; ring
  have together : ∑ o, (h o : ℂ) = (M.L : ℂ) ^ 2 * s := by
    have := sizes_together eps heps T hT P M
    rw [hs, Finset.sum_congr rfl fun o _ => size o, ← Finset.mul_sum] at this
    rw [this]; field_simp
  have le : ∀ o, s * h o ≤ q ^ 2 := fun o => by
    have t : ∑ o, h o = M.L ^ 2 * s := by exact_mod_cast together
    calc s * h o ≤ s * ∑ o, h o := Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ o))
      _ = q ^ 2 := by rw [t]; simp only [q]; ring
  have q1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (Nat.mul_pos M.hL s1)
  let live : Fin k → Finset (Fin (q ^ 2)) := fun o => Finset.univ.filter fun x => (x : ℕ) < s * h o
  have card : ∀ o, (live o).card = s * h o := fun o => by simp only [live]; rw [Fin.card_filter_val_lt, min_eq_right (le o)]
  have ur : ∀ i, u i ∈ ratParts := fun i => ratParts.mul_mem (over_rational q) (number_rational _ _)
  choose K rK sK vK using fun o => spread (ι := Fin (q ^ 2)) ⟨0, q1⟩ (v o) (fun x => if x ∈ live o then u else 0) (fun i => left_rational P _ _ i)
    (fun x i => by split_ifs; exacts [ur i, ratParts.zero_mem]) (by
      have : ∀ x, star (if x ∈ live o then u else 0) ⬝ᵥ (if x ∈ live o then u else 0) = if x ∈ live o then star u ⬝ᵥ u else 0 := fun x => by split_ifs <;> simp
      simp only [this]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card, nsmul_eq_mul, size, usize]
      simp only [q]; push_cast; field_simp)
  obtain ⟨L, hL, S, hS⟩ := branches_that_do (fun p : Fin k × Fin (q ^ 2) => K p.1 p.2) fun p => rK _ _
  refine ⟨q ^ 2, ⟨L, fun o x => S (o, x), hL, fun o => (all_iff eps heps (T g) (hT g) L hL _).2 (by simp only [hS]; exact sK o)⟩, live, q ^ 2, u, q1,
    fun z => P.2 ((smul_eq_zero.1 z).resolve_left (inv_ne_zero q0)), fun o => ?_, fun o x => ?_⟩
  · rw [of_vec eps heps (T g) (hT g), show star (does M.L (M.S o) *ᵥ famNum P.1) ⬝ᵥ (does M.L (M.S o) *ᵥ famNum P.1) = _ from size o, hs, card]
    have : ((M.L : ℂ)⁻¹) ^ 2 * (h o : ℂ) = ((((M.L : ℝ)⁻¹) ^ 2 * h o : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re, Complex.natCast_re]
    have a : (M.L : ℝ) ≠ 0 := by exact_mod_cast L0
    have b : (s : ℝ) ≠ 0 := by exact_mod_cast s0
    simp only [q]; push_cast; field_simp
  · show does L (S (o, x)) *ᵥ v o = _
    rw [hS, vK]

variable {H : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ}

include heps hT in
/-- By `net` and `noRun` alone, an answer that is left with nothing does not come. -/
theorem nothing_left_never_comes (h : ReadInTheTrial eps T H) {g : ℕ} (P : Prep g) (M : Full eps (T g) k) (z : Fin k) (e : does M.L (M.S z) *ᵥ famNum P.1 = 0) :
    H k g P M z = 0 := by
  obtain ⟨N, none, same⟩ := no_run_where_nothing_is_left eps heps T hT P M
  rw [h.net k g P M N same]
  exact h.noRun _ _ _ _ _ (none z e)

/-- **In every trial.** The five lines give each answer its share in every trial there is. No room beside it is asked, and nothing is asked of a member held beside. -/
theorem in_every_trial (h : AsTheInputsSay eps heps T hT H) (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) (o : Fin k) : H k g P M o = M.of eps (T g) P o := by
  classical
  obtain ⟨j, R, live, c, u, c1, -, sh, even⟩ := evened_in_place eps heps T hT P M
  let B := M.andThen eps heps (T g) (hT g) R
  have left : ∀ o x, does B.L (B.S (finProdFinEquiv (o, x))) *ᵥ famNum P.1 = if x ∈ live o then u else 0 := fun o x => (left_by_both eps heps T hT P M R o x).trans (even o x)
  have dead : ∀ o x, x ∉ live o → H (k * j) g P B (finProdFinEquiv (o, x)) = 0 := fun o x hx =>
    nothing_left_never_comes eps heps T hT h.toReadInTheTrial P B _ (by rw [left, if_neg hx])
  have c0 : (c : ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have total : ∑ o, (live o).card = c := by
    have : ∑ o, M.of eps (T g) P o = 1 := M.all (alone P)
    rw [Finset.sum_congr rfl fun o _ => sh o, ← Finset.sum_div, div_eq_one_iff_eq c0] at this
    exact_mod_cast this
  obtain ⟨o₁, -, h₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ o, (live o).card ≠ 0 by omega)
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h₁)
  let γ := H (k * j) g P B (finProdFinEquiv (o₁, x₁))
  have each : ∀ o, H k g P M o = (live o).card * γ := fun o => by
    rw [h.stays k j g P M R o, ← Finset.sum_subset (Finset.subset_univ (live o)) fun x _ hx => dead o x hx,
      Finset.sum_congr rfl fun x hx => h.toReadInTheTrial.alike eps T _ _ P B _ (finProdFinEquiv (o₁, x₁)) (by rw [left, left, if_pos hx, if_pos hx₁]),
      Finset.sum_const, nsmul_eq_mul]
  have whole := h.one k g P M
  simp only [each] at whole
  rw [← Finset.sum_mul, ← Nat.cast_sum, total] at whole
  have g1 : γ = 1 / c := by rw [eq_div_iff c0]; linarith
  rw [each, sh, g1, mul_one_div]

/-- As a trace. -/
theorem the_trace_rule_in_every_trial (h : AsTheInputsSay eps heps T hT H) (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) (o : Fin k) :
    H k g P M o = (rho (alone P).1 * backOf 1 M.L [M.S o]).trace.re :=
  (in_every_trial eps heps T hT h k g P M o).trans (the_share_is_a_trace eps heps (T g) (hT g) 1 M.L le_rfl M.hL _ (alone P)).1

include heps hT in
/-- **The five lines and the shares are one and the same.** -/
theorem the_five_and_no_more (H : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ) :
    AsTheInputsSay eps heps T hT H ↔ ∀ k g P (M : Full eps (T g) k) o, H k g P M o = M.of eps (T g) P o :=
  ⟨fun h => in_every_trial eps heps T hT h, fun h => ((one_and_only_one eps heps T hT H).2 h).1⟩

/-- So that a member held beside and not asked is idle is a theorem, and need not be asked. -/
theorem beside_is_idle (h : AsTheInputsSay eps heps T hT H) : BesideIsIdle eps heps T hT H :=
  ((one_and_only_one eps heps T hT H).2 (in_every_trial eps heps T hT h)).2

/-- Said of marks: where marks run each trial as the five lines say, every answer of every trial comes in the long run as often as its share. -/
theorem marks_in_every_trial (run : ∀ k g : ℕ, Prep g → Full eps (T g) k → Marks k) (h : RunAsTheInputsSay eps heps T hT run) (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) (o : Fin k) :
    Filter.Tendsto (fun N : ℕ => (comings (run k g P M).comes o N : ℝ) / N) Filter.atTop (𝓝 (M.of eps (T g) P o)) := by
  have c : AsTheInputsSay eps heps T hT fun k g P M o => (run k g P M).howOften o :=
    ⟨⟨fun k g P M M' t => funext (h.net k g P M M' t), h.names,
      fun k g P M o e => (run k g P M).howOften_never o (h.noRun k g P M o e), fun k g P M => (run k g P M).every_answer_has_a_how_often.2.2.1⟩, h.stays⟩
  rw [← in_every_trial eps heps T hT c k g P M o]
  exact (run k g P M).every_answer_has_a_how_often.1 o

end APFBuilder.InPlace

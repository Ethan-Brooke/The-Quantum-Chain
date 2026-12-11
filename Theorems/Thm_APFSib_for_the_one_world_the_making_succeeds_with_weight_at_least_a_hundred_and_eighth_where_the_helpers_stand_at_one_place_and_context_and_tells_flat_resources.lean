/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_for_the_one_world_the_making_succeeds_with_weight_at_least_a_hundred_and_eighth_where_the_helpers_stand_at_one_place_and_context_and_tells_flat_resources
title: For the one world, the making succeeds with weight at least a hundred-and-eighth where the helpers stand at one
 place and context, and tells flat resources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 15:43 Pacific: "ok proceed". This seat's making as a helper program (Def and Thm of
 15:29), its fair x-reading (row 201: xread_ahead_behind_half), the builder's quarter word (pass 297: quarterRaw_K,
 qwKtab_fit; quarterNext) and pass 314, and this seat's frame theorem's D_unit and D_sign.
status: THEOREMS, for every sem whose instrument 1 is the one world's x-reading and instrument 2 its quarter word.
statement:
 1. raw_transport: an instrument equal to a raw one has the same maps and next situations, up to the count's cast.
 2. sw_scaled, kron_conjTranspose, kron_left_scaled, kron_right_scaled, sw_complete, meet_split, sw_kron_right,
    sw_split, inst_a_complete: weights on the helpers. A map whose square is c times the identity scales them by c;
    maps whose squares sum to one keep them in all; the meeting's two records split them.
 3. quarter_success_sq, qsucc_sq_sem, quarter_b_succ, count16: each quarter-word success has square a
    twenty-fourth of the identity, so its sixteen successes keep two thirds of every start's weight.
 4. xread_b_half, xread_next_sem: the x-reading on a helper keeps half the weight on the branches that end ahead and
    half on those that end behind, from every start of the pair, and sends the helper one step ahead or behind along
    the axis after its context, at the next context.
 5. quarterNext_snd, meets_of_snd, snd_of_meets: the quarter word's next place and context depend only on the place,
    the context and the branch; the one world's rule of meeting is one place and one context.
 6. tail_formW, inner_formW: the making's tail and middle with their weights. The tail keeps two thirds where its
    helpers meet and the earlier words were successes; the middle keeps a fifty-fourth where its helpers stand at one
    place and context. On that path both quarter words take the same branch, so the helpers move alike.
 7. for_the_one_world_the_making_tells_flat_resources_and_from_helpers_at_one_situation_succeeds_with_weight_at_least_a_108th:
    from every situation the making has a form whose every path told a resource ψ has a rank-one map onto ψ, ψ a
    multiple, not nought, of a flat resource with unit phases, and the carriers stay; and where the two helpers stand
    at one place and context, the paths told a resource leave at least a hundred-and-eighth of every start's weight.
    The two x-readings move the helpers alike with weight one half, the two quarter words take the same success with
    weight a thirty-sixth, and the last word succeeds with weight two thirds.
note: The bound is not the best: only pairs of quarter words on the same branch are counted. The walks home, which
 bring the helpers to one place and context, are the builder's recurrence; the walks out are next here. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_making_as_a_helper_program_has_a_form_at_every_situation_its_paths_told_a_resource_are_rank_one_onto_it_and_for_the_one_world_the_resource_is_flat
import Theorems.Thm_APFSib_at_every_situation_the_one_worlds_x_reading_sends_a_number_one_step_ahead_or_behind_each_with_weight_one_half_whatever_its_start
import Theorems.Thm_APFSib_every_branch_map_of_the_quarter_word_is_a_scalar_times_a_unitary_so_a_walks_monomial_frame_has_entries_of_one_size_and_keeps_the_resource_flat_with_unit_phases

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.CZResourceThm APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm
  APFSib.ResRetry APFSib.HelperProg APFSib.HelperProgThm APFSib.MakeProg APFSib.MakeProgThm

namespace APFSib.MakeWeightThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-- An instrument equal to a raw one: the same branches, maps and next situations, up to the count's cast. -/
theorem raw_transport {S : Type} (I : Inst S) (R : APFSib.WorldInst.RawInst S)
    (h : (⟨I.n, I.K, I.next⟩ : APFSib.WorldInst.RawInst S) = R) :
    ∃ e : I.n = R.n, ∀ j, I.K j = R.K (Fin.cast e j) ∧ I.next j = R.next (Fin.cast e j) := by
  subst h
  exact ⟨rfl, fun j => ⟨rfl, rfl⟩⟩

/-- A map on the helpers whose square is c times the identity scales every start's weight by c. -/
theorem sw_scaled (Z : M4) (c : ℝ) (hZ : Zᴴ * Z = (c : ℂ) • 1) (v : Fin 2 × Fin 2 → ℂ) :
    startWeight (Z *ᵥ v) = c * startWeight v := by
  have key : ∀ u : Fin 2 × Fin 2 → ℂ, ((startWeight u : ℝ) : ℂ) = star u ⬝ᵥ u := by
    intro u
    rw [APFOne.ChainThm.sw_cast]
    simp only [dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl (fun h _ => mul_comm _ _)
  have h : star (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) = (c : ℂ) * (star v ⬝ᵥ v) := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hZ, Matrix.vecMul_smul,
      Matrix.vecMul_one, smul_dotProduct, smul_eq_mul]
  have := (key _).trans (h.trans (congrArg _ (key v).symm))
  exact_mod_cast this

/-- The conjugate transpose of a product map on the two helpers. -/
theorem kron_conjTranspose (A B : M2) : (APFTarget.kron A B)ᴴ = APFTarget.kron Aᴴ Bᴴ := by
  ext p q
  simp only [Matrix.conjTranspose_apply, APFTarget.kron, star_mul']

/-- A map on one helper whose square is c times the identity, beside the identity on the other. -/
theorem kron_left_scaled (A : M2) (c : ℝ) (hA : Aᴴ * A = (c : ℂ) • 1) :
    (APFTarget.kron A (1 : M2))ᴴ * APFTarget.kron A (1 : M2) = (c : ℂ) • 1 := by
  rw [kron_conjTranspose, kron_mulG, hA, Matrix.conjTranspose_one, Matrix.one_mul]
  ext p q
  simp only [APFTarget.kron, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.ext_iff]
  split_ifs <;> simp_all

theorem kron_right_scaled (B : M2) (c : ℝ) (hB : Bᴴ * B = (c : ℂ) • 1) :
    (APFTarget.kron (1 : M2) B)ᴴ * APFTarget.kron (1 : M2) B = (c : ℂ) • 1 := by
  rw [kron_conjTranspose, kron_mulG, hB, Matrix.conjTranspose_one, Matrix.one_mul]
  ext p q
  simp only [APFTarget.kron, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.ext_iff]
  split_ifs <;> simp_all

/-- Maps on the helpers whose squares sum to the identity leave every start's weight in all. -/
theorem sw_complete {n : ℕ} (Z : Fin n → M4) (hZ : ∑ j, (Z j)ᴴ * Z j = 1) (v : Fin 2 × Fin 2 → ℂ) :
    ∑ j, startWeight (Z j *ᵥ v) = startWeight v := by
  have key : ∀ u : Fin 2 × Fin 2 → ℂ, ((startWeight u : ℝ) : ℂ) = star u ⬝ᵥ u := by
    intro u
    rw [APFOne.ChainThm.sw_cast]
    simp only [dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl (fun h _ => mul_comm _ _)
  have h : ∑ j, star (Z j *ᵥ v) ⬝ᵥ (Z j *ᵥ v) = star v ⬝ᵥ v := by
    have e : ∀ j, star (Z j *ᵥ v) ⬝ᵥ (Z j *ᵥ v) = star v ᵥ* ((Z j)ᴴ * Z j) ⬝ᵥ v := by
      intro j
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    simp only [e]
    rw [← sum_dotProduct, ← Matrix.vecMul_sum, hZ, Matrix.vecMul_one]
  have h2 : ((∑ j, startWeight (Z j *ᵥ v) : ℝ) : ℂ) = ((startWeight v : ℝ) : ℂ) := by
    push_cast
    simp only [key]
    exact h
  exact_mod_cast h2

/-- The meeting's two records split every start's weight. -/
theorem meet_split (u : Fin 2 × Fin 2 → ℂ) :
    ∑ r : Fin 2, startWeight ((Matrix.diagonal fun ab : Fin 2 × Fin 2 =>
      if decide (ab.1 = ab.2) = decide (r = 0) then (1 : ℂ) else 0) *ᵥ u) = startWeight u := by
  simp only [startWeight, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ab _ => ?_)
  by_cases h : ab.1 = ab.2 <;> simp [h]

/-- Weight under a map on the second helper: the sum, over the first helper's corners, of the single weights. -/
theorem sw_kron_right (K : M2) (w : Fin 2 × Fin 2 → ℂ) :
    startWeight (APFTarget.kron (1 : M2) K *ᵥ w) =
      ∑ a : Fin 2, ∑ i, Complex.normSq ((K *ᵥ fun b => w (a, b)) i) := by
  simp only [startWeight, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => ?_))
  congr 1
  simp only [Matrix.mulVec, dotProduct, APFTarget.kron, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a <;> simp

theorem sw_split (w : Fin 2 × Fin 2 → ℂ) :
    startWeight w = ∑ a : Fin 2, (Complex.normSq (w (a, 0)) + Complex.normSq (w (a, 1))) := by
  simp only [startWeight, Fintype.sum_prod_type, Fin.sum_univ_two]

section Quarter

open APFSib.Steering APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFSib.FrameThm

/-- Each of the quarter word's sixteen successes, at every situation, has square a twenty-fourth of the identity. -/
theorem quarter_success_sq (x : Sit) (i : Fin 16) :
    ((quarterRaw x).K (Fin.castAdd 16 i))ᴴ * (quarterRaw x).K (Fin.castAdd 16 i) = ((1 / 24 : ℝ) : ℂ) • 1 := by
  obtain ⟨m, hm⟩ := quarterRaw_K x
  obtain ⟨R, κ, α, β, hS, hκ, hα, hβ, -, hR, -, -⟩ := qwKtab_fit x.2.1 (x.2.2.x % 2) (x.2.2.y % 2)
    (Int.emod_two_eq_zero_or_one _) (Int.emod_two_eq_zero_or_one _)
  rw [hm, hS i, smul_smul, smul_smul]
  set c : ℂ := scale 48 * Complex.I ^ m (Fin.castAdd 16 i) * κ i with hc
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e : (D (α i) * R * D (β i))ᴴ * (D (α i) * R * D (β i)) =
      (D (β i))ᴴ * (Rᴴ * ((D (α i))ᴴ * D (α i)) * R) * D (β i) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [e, D_unit _ (hα i), Matrix.mul_one, hR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    D_sign _ (hβ i), smul_smul]
  have hcc : star c * c = ((1 / 48 : ℝ) : ℂ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hc, Complex.normSq_mul, Complex.normSq_mul,
      APFOne.QuarterRaw.normSq_scale' 48 (by norm_num), map_pow, Complex.normSq_I, one_pow, hκ i]
    push_cast; ring
  rw [hcc]
  congr 1
  push_cast; ring

end Quarter

section XRead

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFBridge

/-- **The x-reading on the second helper keeps half the weight on each side.** For a sem whose instrument 1 is the
one world's x-reading, at every situation y and from every start of the two helpers, the branches ending ahead
(0, 1, 4, 5) leave half the weight and those ending behind the other half. -/
theorem xread_b_half (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (y : Sit) (w : Fin 2 × Fin 2 → ℂ) :
    (∑ j : Fin (sem y 1).n, if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then
      startWeight (APFTarget.kron (1 : M2) ((sem y 1).K j) *ᵥ w) else 0) = 1 / 2 * startWeight w ∧
    (∑ j : Fin (sem y 1).n, if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then 0 else
      startWeight (APFTarget.kron (1 : M2) ((sem y 1).K j) *ᵥ w)) = 1 / 2 * startWeight w := by
  obtain ⟨hA, hB, -⟩ := APFSib.WorldJoin.readCoin_fit y.2.1 y.2.2
  have hr : Complex.normSq (scale 8) = 1 / 8 := APFOne.QuarterRaw.normSq_scale' 8 (by norm_num)
  set R := xreadRaw (y.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (y.2.1 + 1)) (qAxis y.2.1)
    (APFOne.TubeForm.tubeFormLinks (qAxis y.2.1)) y.2.2 (readCoin y.2.1 y.2.2) (scale 8)
    (fun q => (y.1, y.2.1 + 1, q)) with hR
  obtain ⟨e, hK⟩ := raw_transport (sem y 1) R ((h1 y).trans (worldXread_eq y))
  have H := fun a : Fin 2 => APFSib.XFairThm.xread_ahead_behind_half (y.2.1 + 1) (qAxis y.2.1)
    (APFOne.TubeForm.tubeFormLinks (y.2.1 + 1)) (APFOne.TubeForm.tubeFormLinks (qAxis y.2.1)) y.2.2
    (readCoin y.2.1 y.2.2) (scale 8) (fun q => (y.1, y.2.1 + 1, q)) hA hB hr (fun b => w (a, b))
  have tr : ∀ f : ℕ → M2 → ℝ, (∑ j : Fin (sem y 1).n, f j.val ((sem y 1).K j)) =
      ∑ j : Fin 8, f j.val (R.K j) := by
    intro f
    refine Fintype.sum_equiv (finCongr e) _ _ (fun j => ?_)
    rw [(hK j).1]
    rfl
  have H0 := H 0
  have H1 := H 1
  simp only [Fin.sum_univ_two] at H0 H1
  constructor
  · rw [tr (fun k K => if k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5 then startWeight (APFTarget.kron (1 : M2) K *ᵥ w) else 0)]
    simp only [Fin.sum_univ_eight, sw_kron_right]
    norm_num
    rw [sw_split, Fin.sum_univ_two]
    linarith [H0.1, H1.1]
  · rw [tr (fun k K => if k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5 then 0 else startWeight (APFTarget.kron (1 : M2) K *ᵥ w))]
    simp only [Fin.sum_univ_eight, sw_kron_right]
    norm_num
    rw [sw_split, Fin.sum_univ_two]
    linarith [H0.2, H1.2]

end XRead

section Succ

open APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

/-- For a sem whose instrument 2 is the one world's quarter word, each success has square a twenty-fourth. -/
theorem qsucc_sq_sem (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (x : Sit) (j : Fin (sem x 2).n) (hj : j.val < 16) :
    ((sem x 2).K j)ᴴ * (sem x 2).K j = ((1 / 24 : ℝ) : ℂ) • 1 := by
  obtain ⟨e, hK⟩ := raw_transport (sem x 2) (quarterRaw x) (h2 x)
  rw [(hK j).1]
  have : Fin.cast e j = Fin.castAdd 16 (⟨j.val, hj⟩ : Fin 16) := Fin.ext rfl
  rw [this]
  exact quarter_success_sq x _

/-- The quarter word on the second helper: its successes leave two thirds of every start's weight. -/
theorem quarter_b_succ (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (y : Sit) (w : Fin 2 × Fin 2 → ℂ) :
    (∑ j : Fin (sem y 2).n, if j.val < 16 then
      startWeight (APFTarget.kron (1 : M2) ((sem y 2).K j) *ᵥ w) else 0) = 2 / 3 * startWeight w := by
  have hn : (sem y 2).n = 16 + 16 := by
    obtain ⟨e, -⟩ := raw_transport (sem y 2) (quarterRaw y) (h2 y)
    exact e
  have e1 : ∀ j : Fin (sem y 2).n, (if j.val < 16 then
      startWeight (APFTarget.kron (1 : M2) ((sem y 2).K j) *ᵥ w) else 0) =
      if j.val < 16 then 1 / 24 * startWeight w else 0 := by
    intro j
    split_ifs with hj
    · exact sw_scaled _ _ (kron_right_scaled _ _ (qsucc_sq_sem sem h2 y j hj)) w
    · rfl
  simp only [e1]
  rw [← Fintype.sum_equiv (finCongr hn).symm (fun j : Fin (16 + 16) => if j.val < 16 then 1 / 24 * startWeight w
    else (0 : ℝ)) _ (fun j => rfl), Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.is_lt, if_true, Fin.val_natAdd]
  simp
  ring

end Succ

section Tail

open APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

/-- **The tail with its weight.** As `tail_form`, for a sem whose instrument 2 is the one world's quarter word, and
with the weight: where `ok` holds and the helpers meet, the paths told a resource leave two thirds of every start's
weight. -/
theorem tail_formW (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (meets : Sit → Sit → Bool) (Fa Fb : M2) (ea eb : Fin 2 → ℂ) (ok : Bool) (s : Fin 4 → Sit) :
    ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Option (Fin 2 × Fin 2 → ℂ)) (endS : ι → Fin 4 → Sit) (K : ι → M4),
      PFormAt (tailP sem meets Fa Fb ea eb ok) s ι tag endS K ∧
      (∀ p ψ, tag p = some ψ → ok = true ∧ ∃ (x : Sit) (j5 : Fin (sem x 2).n) (r : Fin 2), j5.val < 16 ∧
        ψ = resVec Fa Fb ((sem x 2).K j5) ea eb r ∧
        K p *ᵥ (fun ab : Fin 2 × Fin 2 => (Fa *ᵥ ea) ab.1 * (Fb *ᵥ eb) ab.2) = ψ) ∧
      (∀ p, endS p 0 = s 0 ∧ endS p 1 = s 1) ∧
      (ok = true → meets (s 2) (s 3) = true → ∀ u : Fin 2 × Fin 2 → ℂ,
        2 / 3 * startWeight u ≤ ∑ p, if (tag p).isSome then startWeight (K p *ᵥ u) else 0) := by
  by_cases h : meets (s 2) (s 3) = true
  · have hc : ∀ r : Fin 2, PFormAt
        (hact (A := fun _ => Fin 4) (sem := sem) (meets := meets) 3 (fun _ => 2) fun s6 j5 =>
          hret (if ok = true ∧ j5.val < 16 then some (resVec Fa Fb ((sem (s6 3) 2).K j5) ea eb r) else none)) s
        (Σ _j5 : Fin (sem (s 3) 2).n, Unit)
        (fun x => if ok = true ∧ x.1.val < 16 then some (resVec Fa Fb ((sem (s 3) 2).K x.1) ea eb r) else none)
        (fun x => Function.update s 3 ((sem (s 3) 2).next x.1))
        (fun x => 1 * APFTarget.kron (1 : M2) ((sem (s 3) 2).K x.1)) := fun r =>
      form_act (A := fun _ => Fin 4) (sem := sem) (meets := meets) 3 (fun _ => 2) (fun s6 j5 =>
          hret (if ok = true ∧ j5.val < 16 then some (resVec Fa Fb ((sem (s6 3) 2).K j5) ea eb r) else none)) s
        (fun j5 => APFTarget.kron (1 : M2) ((sem (s 3) 2).K j5)) (fun j5 => onWay4_three _) (fun _ => Unit)
        (fun j5 _ => if ok = true ∧ j5.val < 16 then some (resVec Fa Fb ((sem (s 3) 2).K j5) ea eb r) else none)
        (fun j5 _ => Function.update s 3 ((sem (s 3) 2).next j5)) (fun _ _ => 1)
        (fun j5 => form_ret _ _)
    have hm := form_meet_yes (A := fun _ => Fin 4) (sem := sem) (meets := meets) (fun _ r =>
        hact (A := fun _ => Fin 4) (sem := sem) (meets := meets) 3 (fun _ => 2) fun s6 j5 =>
          hret (if ok = true ∧ j5.val < 16 then some (resVec Fa Fb ((sem (s6 3) 2).K j5) ea eb r) else none))
      none s h (fun _ => Σ _j5 : Fin (sem (s 3) 2).n, Unit)
      (fun r x => if ok = true ∧ x.1.val < 16 then some (resVec Fa Fb ((sem (s 3) 2).K x.1) ea eb r) else none)
      (fun _ x => Function.update s 3 ((sem (s 3) 2).next x.1))
      (fun _ x => 1 * APFTarget.kron (1 : M2) ((sem (s 3) 2).K x.1)) hc
    refine ⟨_, inferInstance, _, _, _, hm, ?_, ?_, ?_⟩
    · rintro ⟨r, j5, u⟩ ψ hψ
      simp only at hψ
      split_ifs at hψ with hcnd
      · obtain ⟨hok, h16⟩ := hcnd
        refine ⟨hok, s 3, j5, r, h16, (Option.some_inj.mp hψ).symm, ?_⟩
        rw [← Option.some_inj.mp hψ, Matrix.one_mul, tail_apply]
        rfl
    · rintro ⟨r, j5, u⟩
      exact ⟨Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩
    · intro hok _ u
      rw [Fintype.sum_sigma]
      have key : ∀ r : Fin 2, (∑ y : (Σ _j5 : Fin (sem (s 3) 2).n, Unit),
          if (if ok = true ∧ y.1.val < 16 then some (resVec Fa Fb ((sem (s 3) 2).K y.1) ea eb r) else none).isSome
          then startWeight (((1 * APFTarget.kron (1 : M2) ((sem (s 3) 2).K y.1)) *
            Matrix.diagonal fun ab : Fin 2 × Fin 2 => if decide (ab.1 = ab.2) = decide (r = 0) then 1 else 0) *ᵥ u)
          else 0) = 2 / 3 * startWeight ((Matrix.diagonal fun ab : Fin 2 × Fin 2 =>
            if decide (ab.1 = ab.2) = decide (r = 0) then (1 : ℂ) else 0) *ᵥ u) := by
        intro r
        rw [Fintype.sum_sigma, ← quarter_b_succ sem h2 (s 3)]
        refine Finset.sum_congr rfl (fun j5 _ => ?_)
        rw [Fintype.sum_unique]
        by_cases hj : j5.val < 16
        · simp only [hok, hj, and_self, if_true, Option.isSome_some]
          rw [Matrix.one_mul, ← Matrix.mulVec_mulVec]
        · simp only [hok, hj, and_false, if_false, Option.isSome_none, Bool.false_eq_true]
      simp only [key]
      rw [← Finset.mul_sum, meet_split]
  · refine ⟨Unit, inferInstance, fun _ => none, fun _ => s, fun _ => 1,
      form_meet_no (A := fun _ => Fin 4) (sem := sem) (meets := meets) _ none s h, ?_, ?_, ?_⟩
    · intro p ψ hψ; exact absurd hψ (by simp)
    · intro p; exact ⟨rfl, rfl⟩
    · intro _ hm; exact absurd hm h

end Tail

section Inner

open APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

theorem quarterNext_snd (x y : Sit) (h : x.2 = y.2) (j : Fin 32) : (quarterNext x j).2 = (quarterNext y j).2 := by
  obtain ⟨b, c, p⟩ := x
  obtain ⟨b', c', p'⟩ := y
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  unfold quarterNext
  split_ifs <;> rfl

theorem meets_of_snd (x y : Sit) (h : x.2 = y.2) : APFSib.ResRetry.oneWorldMeets x y = true := by
  unfold APFSib.ResRetry.oneWorldMeets
  simp [h]

theorem snd_of_meets (x y : Sit) (h : APFSib.ResRetry.oneWorldMeets x y = true) : x.2 = y.2 := by
  unfold APFSib.ResRetry.oneWorldMeets at h
  simp only [decide_eq_true_eq] at h
  exact Prod.ext h.1 h.2

/-- Sixteen successes: a constant on each success sums to sixteen times it. -/
theorem count16 (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) (x : Sit) (c : ℝ) :
    (∑ j : Fin (sem x 2).n, if j.val < 16 then c else 0) = 16 * c := by
  have hn : (sem x 2).n = 16 + 16 := by
    obtain ⟨e, -⟩ := raw_transport (sem x 2) (quarterRaw x) (h2 x)
    exact e
  rw [← Fintype.sum_equiv (finCongr hn).symm (fun j : Fin (16 + 16) => if j.val < 16 then c else (0 : ℝ)) _
    (fun j => rfl), Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.is_lt, if_true, Fin.val_natAdd]
  simp

/-- **The middle with its weight.** As `inner_form` for the one world's quarter word and rule of meeting, with the
weight: where the helpers stand at one place and context, the paths told a resource leave at least a fifty-fourth of
every start's weight. -/
theorem inner_formW (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (ea eb : Fin 2 → ℂ) (s : Fin 4 → Sit) :
    ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Option (Fin 2 × Fin 2 → ℂ)) (endS : ι → Fin 4 → Sit) (K : ι → M4),
      PFormAt (innerP sem APFSib.ResRetry.oneWorldMeets ea eb) s ι tag endS K ∧
      (∀ p ψ, tag p = some ψ → ∃ (x3 : Sit) (j3 : Fin (sem x3 2).n) (x4 : Sit) (j4 : Fin (sem x4 2).n) (x5 : Sit)
        (j5 : Fin (sem x5 2).n) (r : Fin 2), j3.val < 16 ∧ j4.val < 16 ∧ j5.val < 16 ∧
        ψ = resVec ((sem x3 2).K j3) ((sem x4 2).K j4) ((sem x5 2).K j5) ea eb r ∧
        K p *ᵥ (fun ab : Fin 2 × Fin 2 => ea ab.1 * eb ab.2) = ψ) ∧
      (∀ p, endS p 0 = s 0 ∧ endS p 1 = s 1) ∧
      (APFSib.ResRetry.oneWorldMeets (s 2) (s 3) = true → ∀ u : Fin 2 × Fin 2 → ℂ,
        1 / 54 * startWeight u ≤ ∑ p, if (tag p).isSome then startWeight (K p *ᵥ u) else 0) := by
  choose ι inst tag endS K hF hP hE hW using fun (Fa Fb : M2) (ok : Bool) (s4 : Fin 4 → Sit) =>
    tail_formW sem h2 APFSib.ResRetry.oneWorldMeets Fa Fb ea eb ok s4
  have hb : ∀ (s' : Fin 4 → Sit) (Fa : M2) (j3ok : Prop) [Decidable j3ok], PFormAt
      (hact (A := fun _ => Fin 4) (sem := sem) (meets := APFSib.ResRetry.oneWorldMeets) 3 (fun _ => 2) fun s4 j4 =>
        tailP sem APFSib.ResRetry.oneWorldMeets Fa ((sem (s4 3) 2).K j4) ea eb (decide (j3ok ∧ j4.val < 16))) s'
      (Σ j4 : Fin (sem (s' 3) 2).n, ι Fa ((sem (s' 3) 2).K j4) (decide (j3ok ∧ j4.val < 16))
        (Function.update s' 3 ((sem (s' 3) 2).next j4)))
      (fun x => tag _ _ _ _ x.2) (fun x => endS _ _ _ _ x.2)
      (fun x => K _ _ _ _ x.2 * APFTarget.kron (1 : M2) ((sem (s' 3) 2).K x.1)) := by
    intro s' Fa j3ok _
    exact form_act (A := fun _ => Fin 4) (sem := sem) (meets := APFSib.ResRetry.oneWorldMeets) 3 (fun _ => 2) _ s'
      (fun j4 => APFTarget.kron (1 : M2) ((sem (s' 3) 2).K j4)) (fun j4 => onWay4_three _) _
      (fun j4 => tag _ _ _ _) (fun j4 => endS _ _ _ _) (fun j4 => K _ _ _ _) (fun j4 => hF _ _ _ _)
  have ha := form_act (A := fun _ => Fin 4) (sem := sem) (meets := APFSib.ResRetry.oneWorldMeets) 2 (fun _ => 2)
    (fun s3 j3 => hact (A := fun _ => Fin 4) (sem := sem) (meets := APFSib.ResRetry.oneWorldMeets) 3 (fun _ => 2)
      fun s4 j4 => tailP sem APFSib.ResRetry.oneWorldMeets ((sem (s3 2) 2).K j3) ((sem (s4 3) 2).K j4) ea eb
        (decide (j3.val < 16 ∧ j4.val < 16))) s
    (fun j3 => APFTarget.kron ((sem (s 2) 2).K j3) (1 : M2)) (fun j3 => onWay4_two _) _ _ _ _
    (fun j3 => hb (Function.update s 2 ((sem (s 2) 2).next j3)) ((sem (s 2) 2).K j3) (j3.val < 16))
  refine ⟨_, inferInstance, _, _, _, ha, ?_, ?_, ?_⟩
  · rintro ⟨j3, j4, p⟩ ψ hψ
    obtain ⟨hok, x5, j5, r, h5, hψe, hK⟩ := hP _ _ _ _ p ψ hψ
    have hok' := of_decide_eq_true hok
    refine ⟨s 2, j3, _, j4, x5, j5, r, hok'.1, hok'.2, h5, hψe, ?_⟩
    rw [← hK]
    simp only
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prod, kron_mulVec_prod, Matrix.one_mulVec,
      Matrix.one_mulVec]
  · rintro ⟨j3, j4, p⟩
    obtain ⟨e0, e1⟩ := hE _ _ _ _ p
    refine ⟨e0.trans ?_, e1.trans ?_⟩
    · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  · intro hco u
    have hs : (s 2).2 = (s 3).2 := snd_of_meets _ _ hco
    have hu := APFOne.ChainThm.sw_nonneg u
    rw [Fintype.sum_sigma]
    have per : ∀ j3 : Fin (sem (s 2) 2).n, (if j3.val < 16 then 1 / 864 * startWeight u else 0) ≤
        ∑ y : (Σ j4 : Fin (sem (Function.update s 2 ((sem (s 2) 2).next j3) 3) 2).n,
          ι ((sem (s 2) 2).K j3) ((sem (Function.update s 2 ((sem (s 2) 2).next j3) 3) 2).K j4)
            (decide (j3.val < 16 ∧ j4.val < 16))
            (Function.update (Function.update s 2 ((sem (s 2) 2).next j3)) 3
              ((sem (Function.update s 2 ((sem (s 2) 2).next j3) 3) 2).next j4))),
          if (tag _ _ _ _ y.2).isSome then startWeight (((K _ _ _ _ y.2 *
            APFTarget.kron (1 : M2) ((sem (Function.update s 2 ((sem (s 2) 2).next j3) 3) 2).K y.1)) *
            APFTarget.kron ((sem (s 2) 2).K j3) (1 : M2)) *ᵥ u) else 0 := by
      intro j3
      have hnn : ∀ y : (Σ j4 : Fin (sem (Function.update s 2 ((sem (s 2) 2).next j3) 3) 2).n,
          ι ((sem (s 2) 2).K j3) ((sem (Function.update s 2 ((sem (s 2) 2).next j3) 3) 2).K j4)
            (decide (j3.val < 16 ∧ j4.val < 16))
            (Function.update (Function.update s 2 ((sem (s 2) 2).next j3)) 3
              ((sem (Function.update s 2 ((sem (s 2) 2).next j3) 3) 2).next j4))),
          0 ≤ if (tag _ _ _ _ y.2).isSome then startWeight (((K _ _ _ _ y.2 *
            APFTarget.kron (1 : M2) ((sem (Function.update s 2 ((sem (s 2) 2).next j3) 3) 2).K y.1)) *
            APFTarget.kron ((sem (s 2) 2).K j3) (1 : M2)) *ᵥ u) else 0 := by
        intro y; split_ifs
        · exact APFOne.ChainThm.sw_nonneg _
        · exact le_refl _
      split_ifs with hj
      · set s' := Function.update s 2 ((sem (s 2) 2).next j3) with hs'
        obtain ⟨e3, hK3⟩ := raw_transport (sem (s 2) 2) (quarterRaw (s 2)) (h2 _)
        obtain ⟨e4, hK4⟩ := raw_transport (sem (s' 3) 2) (quarterRaw (s' 3)) (h2 _)
        set j4 : Fin (sem (s' 3) 2).n := Fin.cast (e3.trans e4.symm) j3 with hj4d
        have hj4 : j4.val < 16 := hj
        have hok : decide (j3.val < 16 ∧ j4.val < 16) = true := decide_eq_true ⟨hj, hj4⟩
        have h33 : s' 3 = s 3 := Function.update_of_ne (by decide) _ _
        have hmeet : APFSib.ResRetry.oneWorldMeets
            ((Function.update s' 3 ((sem (s' 3) 2).next j4)) 2)
            ((Function.update s' 3 ((sem (s' 3) 2).next j4)) 3) = true := by
          apply meets_of_snd
          have e2 : s' 2 = (sem (s 2) 2).next j3 := by rw [hs', Function.update_self]
          rw [Function.update_of_ne (by decide), Function.update_self, e2, (hK3 j3).2, (hK4 j4).2]
          have ec : Fin.cast e4 j4 = Fin.cast e3 j3 := Fin.ext rfl
          rw [ec]
          exact (quarterNext_snd _ _ (by rw [h33]; exact hs.symm) _).symm
        have hw := hW ((sem (s 2) 2).K j3) ((sem (s' 3) 2).K j4) _ (Function.update s' 3 ((sem (s' 3) 2).next j4))
          hok hmeet (APFTarget.kron (1 : M2) ((sem (s' 3) 2).K j4) *ᵥ (APFTarget.kron ((sem (s 2) 2).K j3) (1 : M2) *ᵥ u))
        rw [sw_scaled _ _ (kron_right_scaled _ _ (qsucc_sq_sem sem h2 _ j4 hj4)),
          sw_scaled _ _ (kron_left_scaled _ _ (qsucc_sq_sem sem h2 _ j3 hj))] at hw
        rw [Fintype.sum_sigma]
        refine le_trans ?_ (Finset.single_le_sum (f := fun j4' => ∑ p, _)
          (fun j4' _ => Finset.sum_nonneg (fun p _ => hnn ⟨j4', p⟩)) (Finset.mem_univ j4))
        refine le_trans (le_of_eq (by ring)) (hw.trans (le_of_eq (Finset.sum_congr rfl (fun p _ => ?_))))
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      · exact Finset.sum_nonneg (fun y _ => hnn y)
    calc 1 / 54 * startWeight u = ∑ j3 : Fin (sem (s 2) 2).n, (if j3.val < 16 then 1 / 864 * startWeight u else 0) := by
          rw [count16 sem h2 (s 2)]; ring
      _ ≤ _ := Finset.sum_le_sum (fun j3 _ => per j3)

end Inner

section Make

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFBridge

/-- Where the x-reading sends a number: one step ahead along the axis after its context on branches 0, 1, 4 and 5,
one step behind on the rest, at the next context. -/
theorem xread_next_sem (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (x : Sit) (j : Fin (sem x 1).n) :
    ((sem x 1).next j).2 = (x.2.1 + 1, if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then
      ahead (x.2.1 + 1) x.2.2 else behind (x.2.1 + 1) x.2.2) := by
  set R := xreadRaw (x.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (x.2.1 + 1)) (qAxis x.2.1)
    (APFOne.TubeForm.tubeFormLinks (qAxis x.2.1)) x.2.2 (readCoin x.2.1 x.2.2) (scale 8)
    (fun q => (x.1, x.2.1 + 1, q)) with hR
  obtain ⟨e, hK⟩ := raw_transport (sem x 1) R ((h1 x).trans (worldXread_eq x))
  have hR8 : ∀ k : Fin 8, (R.next k).2 = (x.2.1 + 1, if k.val = 0 ∨ k.val = 1 ∨ k.val = 4 ∨ k.val = 5 then
      ahead (x.2.1 + 1) x.2.2 else behind (x.2.1 + 1) x.2.2) := by
    intro k; fin_cases k <;> rfl
  rw [(hK j).2]
  exact hR8 (Fin.cast e j)

/-- An instrument on the first helper, beside the identity on the second, is complete on the pair. -/
theorem inst_a_complete {S : Type} (I : Inst S) :
    ∑ j, (APFTarget.kron (I.K j) (1 : M2))ᴴ * APFTarget.kron (I.K j) (1 : M2) = 1 := by
  have e : ∀ j, (APFTarget.kron (I.K j) (1 : M2))ᴴ * APFTarget.kron (I.K j) (1 : M2) =
      APFTarget.kron ((I.K j)ᴴ * I.K j) (1 : M2) := by
    intro j
    rw [kron_conjTranspose, kron_mulG, Matrix.conjTranspose_one, Matrix.one_mul]
  simp only [e]
  have hs : ∑ j, APFTarget.kron ((I.K j)ᴴ * I.K j) (1 : M2) = APFTarget.kron (∑ j, (I.K j)ᴴ * I.K j) (1 : M2) := by
    ext p q
    simp only [APFTarget.kron, Matrix.sum_apply, Finset.sum_mul]
  rw [hs, I.sum_one]
  ext p q
  simp only [APFTarget.kron, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

/-- **The making with its weight, for the one world.** For every sem whose instrument 1 is the one world's x-reading
and instrument 2 its quarter word, under the one world's rule of meeting: from every situation the making has a form
whose every path told a resource ψ has a rank-one map onto ψ with ψ a multiple, not nought, of a flat resource with
unit phases, the carriers staying; and where the two helpers stand at one place and context, the paths told a
resource leave at least a hundred-and-eighth of every start's weight. -/
theorem for_the_one_world_the_making_tells_flat_resources_and_from_helpers_at_one_situation_succeeds_with_weight_at_least_a_108th (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) (s : Fin 4 → Sit) :
    ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Option (Fin 2 × Fin 2 → ℂ)) (endS : ι → Fin 4 → Sit) (K : ι → M4),
      PFormAt (makeP sem APFSib.ResRetry.oneWorldMeets) s ι tag endS K ∧
      (∀ p ψ, tag p = some ψ → (∃ ρ : Fin 2 × Fin 2 → ℂ, K p = Matrix.vecMulVec ψ ρ) ∧
        ∃ (c : ℂ) (u1 u2 : Fin 2 → ℂ), c ≠ 0 ∧ (∀ x, ‖u1 x‖ = 1) ∧ (∀ y, ‖u2 y‖ = 1) ∧ ψ = c • flatRes u1 u2) ∧
      (∀ p, endS p 0 = s 0 ∧ endS p 1 = s 1) ∧
      (APFSib.ResRetry.oneWorldMeets (s 2) (s 3) = true → ∀ v : Fin 2 × Fin 2 → ℂ,
        1 / 108 * startWeight v ≤ ∑ p, if (tag p).isSome then startWeight (K p *ᵥ v) else 0) := by
  obtain ⟨rdSide, axis, hc, -⟩ := APFOne.ReadAxisThm.the_x_reading_leaves_a_corner_read_on_a_unit_axis sem h1
  have hx : ∀ (x : Sit) (j : Fin (sem x 1).n), ∃ (κ : ℂ) (ρ : Fin 2 → ℂ),
      (sem x 1).K j = κ • Matrix.vecMulVec (cornerOf j) ρ := fun x j => by
    obtain ⟨κ, h⟩ := hc x j
    exact ⟨κ, _, h⟩
  choose ι inst tag endS K hF hP hE hW using fun (ea eb : Fin 2 → ℂ) (s' : Fin 4 → Sit) =>
    inner_formW sem h2 ea eb s'
  have hb : ∀ (s' : Fin 4 → Sit) (ea : Fin 2 → ℂ), PFormAt
      (hact (A := fun _ => Fin 4) (sem := sem) (meets := APFSib.ResRetry.oneWorldMeets) 3 (fun _ => 1) fun _ j2 =>
        innerP sem APFSib.ResRetry.oneWorldMeets ea (cornerOf j2)) s'
      (Σ j2 : Fin (sem (s' 3) 1).n, ι ea (cornerOf j2) (Function.update s' 3 ((sem (s' 3) 1).next j2)))
      (fun x => tag _ _ _ x.2) (fun x => endS _ _ _ x.2)
      (fun x => K _ _ _ x.2 * APFTarget.kron (1 : M2) ((sem (s' 3) 1).K x.1)) := fun s' ea =>
    form_act (A := fun _ => Fin 4) (sem := sem) (meets := APFSib.ResRetry.oneWorldMeets) 3 (fun _ => 1) _ s'
      (fun j2 => APFTarget.kron (1 : M2) ((sem (s' 3) 1).K j2)) (fun j2 => onWay4_three _) _
      (fun j2 => tag _ _ _) (fun j2 => endS _ _ _) (fun j2 => K _ _ _) (fun j2 => hF _ _ _)
  have ha := form_act (A := fun _ => Fin 4) (sem := sem) (meets := APFSib.ResRetry.oneWorldMeets) 2 (fun _ => 1)
    (fun _ j1 => hact (A := fun _ => Fin 4) (sem := sem) (meets := APFSib.ResRetry.oneWorldMeets) 3 (fun _ => 1)
      fun _ j2 => innerP sem APFSib.ResRetry.oneWorldMeets (cornerOf j1) (cornerOf j2)) s
    (fun j1 => APFTarget.kron ((sem (s 2) 1).K j1) (1 : M2)) (fun j1 => onWay4_two _) _ _ _ _
    (fun j1 => hb (Function.update s 2 ((sem (s 2) 1).next j1)) (cornerOf j1))
  refine ⟨_, inferInstance, _, _, _, ha, ?_, ?_, ?_⟩
  · rintro ⟨j1, j2, p⟩ ψ hψ
    obtain ⟨x3, j3, x4, j4, x5, j5, r, h3, h4, h5, hψe, hK⟩ := hP _ _ _ p ψ hψ
    obtain ⟨κ1, ρ1, e1⟩ := hx (s 2) j1
    obtain ⟨κ2, ρ2, e2⟩ := hx (Function.update s 2 ((sem (s 2) 1).next j1) 3) j2
    obtain ⟨a3, b3, c3⟩ := quarter_success_flat_sem sem h2 x3 j3 h3
    obtain ⟨a4, b4, -⟩ := quarter_success_flat_sem sem h2 x4 j4 h4
    obtain ⟨a5, b5, c5⟩ := quarter_success_flat_sem sem h2 x5 j5 h5
    refine ⟨⟨(κ1 * κ2) • fun xy : Fin 2 × Fin 2 => ρ1 xy.1 * ρ2 xy.2, ?_⟩, ?_⟩
    · simp only
      have hk : APFTarget.kron (κ1 • Matrix.vecMulVec (cornerOf j1) ρ1) (κ2 • Matrix.vecMulVec (cornerOf j2) ρ2) =
          (κ1 * κ2) • APFTarget.kron (Matrix.vecMulVec (cornerOf j1) ρ1) (Matrix.vecMulVec (cornerOf j2) ρ2) := by
        ext p q
        simp only [APFTarget.kron, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [e1, e2, Matrix.mul_assoc, kron_mulG, Matrix.one_mul, Matrix.mul_one, hk, kron_vecMulVec, Matrix.mul_smul,
        mul_vecMulVec', hK]
      ext p q
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [hψe]
      exact resVec_flat _ _ _ j1 j2 r a3 b3 a4 b4 a5 b5 c5
  · rintro ⟨j1, j2, p⟩
    obtain ⟨e0, e1⟩ := hE _ _ _ p
    refine ⟨e0.trans ?_, e1.trans ?_⟩
    · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  · intro hco v
    have hs : (s 2).2 = (s 3).2 := snd_of_meets _ _ hco
    rw [Fintype.sum_sigma]
    have per : ∀ j1 : Fin (sem (s 2) 1).n,
        1 / 108 * startWeight (APFTarget.kron ((sem (s 2) 1).K j1) (1 : M2) *ᵥ v) ≤
        ∑ y : (Σ j2 : Fin (sem (Function.update s 2 ((sem (s 2) 1).next j1) 3) 1).n,
          ι (cornerOf j1) (cornerOf j2) (Function.update (Function.update s 2 ((sem (s 2) 1).next j1)) 3
            ((sem (Function.update s 2 ((sem (s 2) 1).next j1) 3) 1).next j2))),
          if (tag _ _ _ y.2).isSome then startWeight (((K _ _ _ y.2 *
            APFTarget.kron (1 : M2) ((sem (Function.update s 2 ((sem (s 2) 1).next j1) 3) 1).K y.1)) *
            APFTarget.kron ((sem (s 2) 1).K j1) (1 : M2)) *ᵥ v) else 0 := by
      intro j1
      set s' := Function.update s 2 ((sem (s 2) 1).next j1) with hs'
      set w1 := APFTarget.kron ((sem (s 2) 1).K j1) (1 : M2) *ᵥ v with hw1
      have h33 : s' 3 = s 3 := Function.update_of_ne (by decide) _ _
      have term : ∀ j2 : Fin (sem (s' 3) 1).n,
          (if (j2.val = 0 ∨ j2.val = 1 ∨ j2.val = 4 ∨ j2.val = 5) ↔
              (j1.val = 0 ∨ j1.val = 1 ∨ j1.val = 4 ∨ j1.val = 5) then
            1 / 54 * startWeight (APFTarget.kron (1 : M2) ((sem (s' 3) 1).K j2) *ᵥ w1) else 0) ≤
          ∑ p : ι (cornerOf j1) (cornerOf j2) (Function.update s' 3 ((sem (s' 3) 1).next j2)),
            if (tag _ _ _ p).isSome then startWeight (((K _ _ _ p *
              APFTarget.kron (1 : M2) ((sem (s' 3) 1).K j2)) *
              APFTarget.kron ((sem (s 2) 1).K j1) (1 : M2)) *ᵥ v) else 0 := by
        intro j2
        split_ifs with hd
        · have hmeet : APFSib.ResRetry.oneWorldMeets
              ((Function.update s' 3 ((sem (s' 3) 1).next j2)) 2)
              ((Function.update s' 3 ((sem (s' 3) 1).next j2)) 3) = true := by
            apply meets_of_snd
            have e2 : s' 2 = (sem (s 2) 1).next j1 := by rw [hs', Function.update_self]
            have hc1 : (s' 3).2.1 = (s 2).2.1 := by rw [h33, hs]
            have hc2 : (s' 3).2.2 = (s 2).2.2 := by rw [h33, hs]
            rw [Function.update_of_ne (by decide), Function.update_self, e2, xread_next_sem sem h1,
              xread_next_sem sem h1, hc1, hc2]
            by_cases h1d : j1.val = 0 ∨ j1.val = 1 ∨ j1.val = 4 ∨ j1.val = 5
            · rw [if_pos h1d, if_pos (hd.mpr h1d)]
            · rw [if_neg h1d, if_neg (fun h => h1d (hd.mp h))]
          have hw := hW (cornerOf j1) (cornerOf j2) (Function.update s' 3 ((sem (s' 3) 1).next j2)) hmeet
            (APFTarget.kron (1 : M2) ((sem (s' 3) 1).K j2) *ᵥ w1)
          refine hw.trans (le_of_eq (Finset.sum_congr rfl (fun p _ => ?_)))
          simp only [hw1, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        · exact Finset.sum_nonneg (fun p _ => by split_ifs; exact APFOne.ChainThm.sw_nonneg _; exact le_refl _)
      rw [Fintype.sum_sigma]
      refine le_trans ?_ (Finset.sum_le_sum (fun j2 _ => term j2))
      have hx2 := xread_b_half sem h1 (s' 3) w1
      by_cases h1d : j1.val = 0 ∨ j1.val = 1 ∨ j1.val = 4 ∨ j1.val = 5
      · have e : ∀ j2 : Fin (sem (s' 3) 1).n,
            (if (j2.val = 0 ∨ j2.val = 1 ∨ j2.val = 4 ∨ j2.val = 5) ↔
                (j1.val = 0 ∨ j1.val = 1 ∨ j1.val = 4 ∨ j1.val = 5) then
              1 / 54 * startWeight (APFTarget.kron (1 : M2) ((sem (s' 3) 1).K j2) *ᵥ w1) else 0) =
            1 / 54 * (if j2.val = 0 ∨ j2.val = 1 ∨ j2.val = 4 ∨ j2.val = 5 then
              startWeight (APFTarget.kron (1 : M2) ((sem (s' 3) 1).K j2) *ᵥ w1) else 0) := by
          intro j2
          by_cases h2d : j2.val = 0 ∨ j2.val = 1 ∨ j2.val = 4 ∨ j2.val = 5
          · rw [if_pos (iff_of_true h2d h1d), if_pos h2d]
          · rw [if_neg (fun h => h2d (h.mpr h1d)), if_neg h2d, mul_zero]
        rw [Finset.sum_congr rfl (fun j2 _ => e j2), ← Finset.mul_sum, hx2.1]
        apply le_of_eq; ring
      · have e : ∀ j2 : Fin (sem (s' 3) 1).n,
            (if (j2.val = 0 ∨ j2.val = 1 ∨ j2.val = 4 ∨ j2.val = 5) ↔
                (j1.val = 0 ∨ j1.val = 1 ∨ j1.val = 4 ∨ j1.val = 5) then
              1 / 54 * startWeight (APFTarget.kron (1 : M2) ((sem (s' 3) 1).K j2) *ᵥ w1) else 0) =
            1 / 54 * (if j2.val = 0 ∨ j2.val = 1 ∨ j2.val = 4 ∨ j2.val = 5 then 0 else
              startWeight (APFTarget.kron (1 : M2) ((sem (s' 3) 1).K j2) *ᵥ w1)) := by
          intro j2
          by_cases h2d : j2.val = 0 ∨ j2.val = 1 ∨ j2.val = 4 ∨ j2.val = 5
          · rw [if_neg (fun h => h1d (h.mp h2d)), if_pos h2d, mul_zero]
          · rw [if_pos (iff_of_false h2d h1d), if_neg h2d]
        rw [Finset.sum_congr rfl (fun j2 _ => e j2), ← Finset.mul_sum, hx2.2]
        apply le_of_eq; ring
    calc 1 / 108 * startWeight v =
          ∑ j1 : Fin (sem (s 2) 1).n, 1 / 108 * startWeight (APFTarget.kron ((sem (s 2) 1).K j1) (1 : M2) *ᵥ v) := by
          rw [← Finset.mul_sum, sw_complete _ (inst_a_complete (sem (s 2) 1)) v]
      _ ≤ _ := Finset.sum_le_sum (fun j1 _ => per j1)

end Make

end APFSib.MakeWeightThm

/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFBridge_one_way_at_a_place_through_any_links_meets_Paper_5s_sound_target_items_i_to_iv_on_a_carrier_of_rank_two_and_one_rank_serves_every_place
title: The bridge at one place. One way through any links, at any place, made into Paper 5's fragment, meets the sound target: every effect is a positive contraction, every state a density matrix, each measurement's effects sum to one, and the world's weight is the real part of a trace, on a carrier of rank two; and one rank serves every place. In particular under the tube form
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 15:21 Pacific: "keep motion supplied - we will derive eventually. continue
 with bridge." Amendment F, item 2. Sib's row 110 (effects summed over outcomes, states mixed). Row 104's target.
 The facts this rests on, on file: each tick through any links doubles the weight of a field held at finitely many
 places (pass 238); a turn at each place with its links (Sib); the mirror file's iPow and turn lemmas.
status: Every statement is about the SUPPLIED one world, one way, through any links, read by the bridge typed beside
 this file. Nothing is derived from the inputs. The bridge's mixtures and coarse grainings are its choices. Items (v)
 and (vi) are not here. Nothing here says a weight is a probability.
statement: in words.
 1. A list of steps through any links is additive and keeps whole multiples, place by place, and it commutes with
    the quarter turn of every number.
 2. So the part on side s that a list leaves at q, from v held at p alone, is f times the row's first entry plus b
    times its second, where f and b are v's two parts as complex numbers; and the record weight there is the
    squared length of that.
 3. A list with no making, from a field held at finitely many places, leaves a field held at the places it can
    reach, and its weight summed there is two to the ticks times the weight it started with.
 4. So a measurement's record weights over all its outcomes sum to two to the ticks times the number's weight, and
    its outer products over all its outcomes sum to two to the ticks times one.
 5. (i) Every effect, a measurement and a set of its outcomes, scaled down by two for each tick, is a positive
    contraction. (ii) Every mixture's matrix is a density matrix. (iii) Each measurement's effects sum to one.
    (iv) The world's weight of an effect on a mixture is the real part of the trace of their product.
 6. So the bridge at every place meets the sound target on a carrier of rank two, and one rank serves every place
    (KRank). In particular under the tube form.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. The sound target holds for any links;
 the tube form is not needed for it.
-/
import Definitions.Def_APFBridge_OneWayAtAPlaceAsPaper5sFragmentMixturesOfNumbersHeldThereAndWordsReadAtEveryPlaceAndSide
import Theorems.Thm_APFOne_a_word_through_links_reads_a_numbers_mirror_as_the_word_through_the_links_turned_over_so_where_every_loop_count_is_nought_or_a_half_turn_no_word_sees_the_mirror
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_every_turn_keeps_the_weight_each_tick_doubles_it_and_each_test_shares_it_out_so_the_forced_score_does_the_same
import Definitions.Def_APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace
import Theorems.Thm_APFTarget_the_literal_saturation_K_gives_the_gaussian_rational_reading_which_gives_the_closure_reading_and_a_fragment_of_one_state_and_one_effect_fails_the_closure_reading

set_option autoImplicit false
open APFPaper6.TurnRule3 APFSib.Links

namespace APFBridge

theorem iPow_lin2 (n : ZMod 4) (a b : ℤ) (X Y : Num4) :
    iPow n (lin2 a b X Y) = lin2 a b (iPow n X) (iPow n Y) := by
  rcases APFOne.Mirror.iPow_lit n with rfl | rfl | rfl | rfl
  · rfl
  · show iTurn _ = lin2 a b (iTurn X) (iTurn Y)
    simp only [iTurn_apply, lin2]; ext <;> simp <;> ring
  · show iTurn (iTurn _) = lin2 a b (iTurn (iTurn X)) (iTurn (iTurn Y))
    simp only [iTurn_apply, lin2]; ext <;> simp <;> ring
  · show iTurn (iTurn (iTurn _)) = lin2 a b (iTurn (iTurn (iTurn X))) (iTurn (iTurn (iTurn Y)))
    simp only [iTurn_apply, lin2]; ext <;> simp <;> ring

theorem relay_lin2 (a b : ℤ) (X Y : Num4) :
    APFPaper6.MarkWorld.relay (lin2 a b X Y) =
      lin2 a b (APFPaper6.MarkWorld.relay X) (APFPaper6.MarkWorld.relay Y) := by
  simp only [APFPaper6.MarkWorld.relay, lin2]; ext <;> simp <;> ring

theorem trueFrom_lin2 (a b : ℤ) (X Y X' Y' : Num4) :
    trueFrom (lin2 a b X Y) (lin2 a b X' Y') = lin2 a b (trueFrom X X') (trueFrom Y Y') := by
  simp only [trueFrom, lin2]

theorem tick_lin2 (k : Fin 3) (lnk : V3 → ZMod 4) (a b : ℤ) (ψ φ : V3 → Num4) :
    tickThrough k lnk (fun q => lin2 a b (ψ q) (φ q)) =
      fun q => lin2 a b (tickThrough k lnk ψ q) (tickThrough k lnk φ q) := by
  funext q
  simp only [tickThrough]
  rw [relay_lin2, relay_lin2, iPow_lin2, iPow_lin2, trueFrom_lin2]

theorem partOn_lin2 (s : Bool) (a b : ℤ) (X Y : Num4) :
    APFPaper6.MarkWorld.partOn s (lin2 a b X Y) =
      lin2 a b (APFPaper6.MarkWorld.partOn s X) (APFPaper6.MarkWorld.partOn s Y) := by
  cases s <;> simp [APFPaper6.MarkWorld.partOn, lin2]

theorem lin2_zero (a b : ℤ) : lin2 a b ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp [lin2]

theorem make_lin2 (q0 : V3) (s : Bool) (a b : ℤ) (ψ φ : V3 → Num4) :
    APFOne.AtAPlace.makeAt q0 s (fun q => lin2 a b (ψ q) (φ q)) =
      fun q => lin2 a b (APFOne.AtAPlace.makeAt q0 s ψ q) (APFOne.AtAPlace.makeAt q0 s φ q) := by
  funext q
  simp only [APFOne.AtAPlace.makeAt, APFPaper6.MarkGrid.onlyAt]
  split_ifs
  · exact partOn_lin2 s a b _ _
  · exact (lin2_zero a b).symm

theorem iTurn_lin2 (a b : ℤ) (X Y : Num4) : iTurn (lin2 a b X Y) = lin2 a b (iTurn X) (iTurn Y) := by
  simp only [iTurn_apply, lin2]; ext <;> simp <;> ring

theorem runThrough_lin2 (L : APFOne.Quarter.LinksQ) (a b : ℤ) (l : List APFOne.Mirror.OneStep) :
    ∀ ψ φ : V3 → Num4, APFOne.Mirror.runThrough L l (fun q => lin2 a b (ψ q) (φ q)) =
      fun q => lin2 a b (APFOne.Mirror.runThrough L l ψ q) (APFOne.Mirror.runThrough L l φ q) := by
  induction l with
  | nil => intro ψ φ; rfl
  | cons st l ih =>
    intro ψ φ
    cases st with
    | tick k =>
      simp only [APFOne.Mirror.runThrough]
      rw [tick_lin2, ih]
    | make q s =>
      simp only [APFOne.Mirror.runThrough]
      rw [make_lin2, ih]
    | knock =>
      simp only [APFOne.Mirror.runThrough]
      have e : (fun p => iTurn (lin2 a b (ψ p) (φ p))) = fun p => lin2 a b (iTurn (ψ p)) (iTurn (φ p)) :=
        funext fun p => iTurn_lin2 a b _ _
      rw [e, ih]

theorem runThrough_iTurn (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (ψ : V3 → Num4) :
    APFOne.Mirror.runThrough L l (fun q => iTurn (ψ q)) = fun q => iTurn (APFOne.Mirror.runThrough L l ψ q) := by
  have e : APFOne.Quarter.turnLinksAll (fun _ => (1 : ZMod 4)) L = L := by
    funext k
    exact turnLinks_const k 1 (L k)
  have h := APFOne.Mirror.runThrough_turned (fun _ => (1 : ZMod 4)) L l ψ
  rw [e] at h
  exact h

theorem onlyAt_decomp (p : V3) (v : Num4) :
    APFPaper6.MarkGrid.onlyAt p v = fun q =>
      lin2 1 1 (lin2 v.r v.x (APFPaper6.MarkGrid.onlyAt p e1 q) (iTurn (APFPaper6.MarkGrid.onlyAt p e1 q)))
        (lin2 v.y v.z (APFPaper6.MarkGrid.onlyAt p e2 q) (iTurn (APFPaper6.MarkGrid.onlyAt p e2 q))) := by
  funext q
  simp only [APFPaper6.MarkGrid.onlyAt]
  split_ifs
  · simp only [iTurn_apply, lin2, e1, e2]; ext <;> simp
  · simp only [iTurn_apply, lin2]; ext <;> simp

theorem cpart_lin2 (s : Bool) (a b : ℤ) (X Y : Num4) :
    cpart s (lin2 a b X Y) = (a : ℂ) * cpart s X + (b : ℂ) * cpart s Y := by
  cases s <;> apply Complex.ext <;> simp [cpart, lin2]

theorem cpart_iTurn (s : Bool) (X : Num4) : cpart s (iTurn X) = Complex.I * cpart s X := by
  cases s <;> apply Complex.ext <;> simp [cpart, iTurn_apply]

theorem vec_zero (v : Num4) : vec v 0 = (v.r : ℂ) + (v.x : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [vec, cpart]

theorem vec_one (v : Num4) : vec v 1 = (v.y : ℂ) + (v.z : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [vec, cpart]

theorem cpart_run (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (p q : V3) (s : Bool) (v : Num4) :
    cpart s (APFOne.Mirror.runThrough L l (APFPaper6.MarkGrid.onlyAt p v) q) =
      vec v 0 * row L l p q s 0 + vec v 1 * row L l p q s 1 := by
  rw [onlyAt_decomp, runThrough_lin2]
  have hA := runThrough_lin2 L v.r v.x l (APFPaper6.MarkGrid.onlyAt p e1)
    (fun q => iTurn (APFPaper6.MarkGrid.onlyAt p e1 q))
  have hB := runThrough_lin2 L v.y v.z l (APFPaper6.MarkGrid.onlyAt p e2)
    (fun q => iTurn (APFPaper6.MarkGrid.onlyAt p e2 q))
  rw [hA, hB, runThrough_iTurn, runThrough_iTurn]
  simp only [cpart_lin2, cpart_iTurn]
  rw [vec_zero, vec_one]
  simp only [row, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

theorem weight_partOn (s : Bool) (X : Num4) :
    ((weight (APFPaper6.MarkWorld.partOn s X) : ℤ) : ℝ) = Complex.normSq (cpart s X) := by
  cases s <;> simp [weight, APFPaper6.MarkWorld.partOn, cpart, Complex.normSq_apply] <;> ring

theorem reading_eq (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (p q : V3) (s : Bool) (v : Num4) :
    ((reading L l p q s v : ℤ) : ℝ) = Complex.normSq (vec v 0 * row L l p q s 0 + vec v 1 * row L l p q s 1) := by
  unfold reading
  rw [weight_partOn, cpart_run]


theorem noMake_tail {st : APFOne.Mirror.OneStep} {l : List APFOne.Mirror.OneStep} (h : NoMake (st :: l)) :
    NoMake l := fun st' hst q s => h st' (List.mem_cons.2 (Or.inr hst)) q s

theorem tick_zero_off (k : Fin 3) (lnk : V3 → ZMod 4) (S : Finset V3) (ψ : V3 → Num4)
    (hS : ∀ q, q ∉ S → ψ q = ⟨0, 0, 0, 0⟩) :
    ∀ q, q ∉ S.image (APFPaper6.MarkGrid.ahead k) ∪ S.image (APFPaper6.MarkGrid.behind k) →
      tickThrough k lnk ψ q = ⟨0, 0, 0, 0⟩ := by
  intro q hq
  have h1 : APFPaper6.MarkGrid.behind k q ∉ S := fun h => hq (Finset.mem_union.2 (Or.inl
    (Finset.mem_image.2 ⟨_, h, APFSib.Links.ahead_behind k q⟩)))
  have h2 : APFPaper6.MarkGrid.ahead k q ∉ S := fun h => hq (Finset.mem_union.2 (Or.inr
    (Finset.mem_image.2 ⟨_, h, APFPaper6.MarkGrid.the_place_behind_the_place_ahead k q⟩)))
  simp only [tickThrough, hS _ h1, hS _ h2]
  rw [show APFPaper6.MarkWorld.relay ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ from rfl, iPow_zero_num, iPow_zero_num]
  rfl

theorem run_zero_off (L : APFOne.Quarter.LinksQ) : ∀ (l : List APFOne.Mirror.OneStep) (S : Finset V3)
    (ψ : V3 → Num4), NoMake l → (∀ q, q ∉ S → ψ q = ⟨0, 0, 0, 0⟩) →
      ∀ q, q ∉ reach S l → APFOne.Mirror.runThrough L l ψ q = ⟨0, 0, 0, 0⟩ := by
  intro l
  induction l with
  | nil => intro S ψ _ hS q hq; exact hS q hq
  | cons st l ih =>
    intro S ψ hl hS q hq
    cases st with
    | tick k =>
      exact ih _ _ (noMake_tail hl) (tick_zero_off k (L k) S ψ hS) q hq
    | make q0 s => exact absurd rfl (hl _ (List.mem_cons_self) q0 s)
    | knock =>
      refine ih S (fun p => iTurn (ψ p)) (noMake_tail hl) (fun p hp => ?_) q hq
      rw [hS p hp]; rfl

theorem run_weight_sum (L : APFOne.Quarter.LinksQ) : ∀ (l : List APFOne.Mirror.OneStep) (S : Finset V3)
    (ψ : V3 → Num4), NoMake l → (∀ q, q ∉ S → ψ q = ⟨0, 0, 0, 0⟩) →
      ∑ q ∈ reach S l, weight (APFOne.Mirror.runThrough L l ψ q) = 2 ^ ticks l * ∑ q ∈ S, weight (ψ q) := by
  intro l
  induction l with
  | nil => intro S ψ _ _; simp [reach, ticks, APFOne.Mirror.runThrough]
  | cons st l ih =>
    intro S ψ hl hS
    cases st with
    | tick k =>
      show ∑ q ∈ reach (S.image (APFPaper6.MarkGrid.ahead k) ∪ S.image (APFPaper6.MarkGrid.behind k)) l,
          weight (APFOne.Mirror.runThrough L l (tickThrough k (L k) ψ) q) = 2 ^ (ticks l + 1) * _
      rw [ih _ _ (noMake_tail hl) (tick_zero_off k (L k) S ψ hS),
        APFOne.Quarter.the_field_rule_through_any_links_doubles_the_weight k (L k) ψ S hS]
      ring
    | make q0 s => exact absurd rfl (hl _ (List.mem_cons_self) q0 s)
    | knock =>
      show ∑ q ∈ reach S l, weight (APFOne.Mirror.runThrough L l (fun p => iTurn (ψ p)) q) =
        2 ^ ticks l * _
      rw [ih S (fun p => iTurn (ψ p)) (noMake_tail hl) (fun p hp => by rw [hS p hp]; rfl)]
      congr 1
      exact Finset.sum_congr rfl (fun p _ => APFOne.Quarter.iPow_keeps_the_weight 1 (ψ p))

theorem weight_onlyAt_sum (p : V3) (v : Num4) :
    ∑ q ∈ ({p} : Finset V3), weight (APFPaper6.MarkGrid.onlyAt p v q) = weight v := by
  simp [APFPaper6.MarkGrid.onlyAt]

theorem onlyAt_zero_off (p : V3) (v : Num4) :
    ∀ q, q ∉ ({p} : Finset V3) → APFPaper6.MarkGrid.onlyAt p v q = ⟨0, 0, 0, 0⟩ := by
  intro q hq
  simp only [Finset.mem_singleton] at hq
  simp [APFPaper6.MarkGrid.onlyAt, hq]

theorem weight_split (X : Num4) :
    weight X = weight (APFPaper6.MarkWorld.partOn true X) + weight (APFPaper6.MarkWorld.partOn false X) := by
  simp [weight, APFPaper6.MarkWorld.partOn]; ring

/-- The share-out at a place: a measurement's readings over all its outcomes sum to two to the ticks times the
number's weight. -/
theorem readings_sum (L : APFOne.Quarter.LinksQ) (p : V3) (m : Meas) (v : Num4) :
    ∑ o : Out p m, (reading L m.1 p o.1.1 o.2 v : ℝ) = (2 : ℝ) ^ ticks m.1 * (weight v : ℝ) := by
  rw [Fintype.sum_prod_type]
  have e : ∀ q : {q : V3 // q ∈ reach {p} m.1}, ∑ s : Bool, (reading L m.1 p q.1 s v : ℝ) =
      (weight (APFOne.Mirror.runThrough L m.1 (APFPaper6.MarkGrid.onlyAt p v) q.1) : ℝ) := by
    intro q
    rw [Fintype.sum_bool, weight_split]
    unfold reading
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun q _ => e q)]
  rw [Finset.sum_coe_sort (reach {p} m.1)
    (fun q => (weight (APFOne.Mirror.runThrough L m.1 (APFPaper6.MarkGrid.onlyAt p v) q) : ℝ))]
  have h := run_weight_sum L m.1 {p} (APFPaper6.MarkGrid.onlyAt p v) m.2 (onlyAt_zero_off p v)
  rw [weight_onlyAt_sum] at h
  exact_mod_cast h


theorem herm_outer (a : Fin 2 → ℂ) : APFTarget.Herm (outer a) := by
  intro i j
  simp only [outer, star_mul', star_star]
  ring

theorem form_outer (a v : Fin 2 → ℂ) :
    (∑ i, ∑ j, star (v i) * outer a i j * v j) = star (a 0 * v 0 + a 1 * v 1) * (a 0 * v 0 + a 1 * v 1) := by
  simp only [Fin.sum_univ_two, outer, star_add, star_mul']
  ring

theorem re_star_mul_self (w : ℂ) : (star w * w).re = Complex.normSq w := by
  rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

theorem pos_outer (a : Fin 2 → ℂ) : APFTarget.Pos (outer a) := by
  refine ⟨herm_outer a, fun v => ?_⟩
  rw [form_outer, re_star_mul_self]
  exact Complex.normSq_nonneg _

theorem pos_cmul {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : APFTarget.Pos M) (c : ℝ) (hc : 0 ≤ c) :
    APFTarget.Pos (fun i j => (c : ℂ) * M i j) := by
  refine ⟨fun i j => ?_, fun v => ?_⟩
  · show (c : ℂ) * M j i = star ((c : ℂ) * M i j)
    rw [hM.1 i j, star_mul', Complex.star_def, Complex.conj_ofReal]
  · have e : (∑ i, ∑ j, star (v i) * ((c : ℂ) * M i j) * v j) =
        (c : ℂ) * ∑ i, ∑ j, star (v i) * M i j * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [e, Complex.re_ofReal_mul]
    exact mul_nonneg hc (hM.2 v)

theorem ket_eq_outer (u : Fin 2 → ℂ) : ket u = outer (fun i => star (u i)) := by
  funext i j
  simp only [ket, outer, star_star]

theorem normSq_vec (v : Num4) :
    Complex.normSq (vec v 0) + Complex.normSq (vec v 1) = (weight v : ℝ) := by
  rw [vec_zero, vec_one]
  simp [Complex.normSq_apply, weight]
  ring

theorem weight_pos (v : Num4) (h : weight v ≠ 0) : (0 : ℝ) < (weight v : ℝ) := by
  have h0 : 0 ≤ weight v := by unfold weight; positivity
  exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h)

/-- Polarization: a measurement's outer products over all its outcomes sum to two to the ticks times one. -/
theorem row_sums (L : APFOne.Quarter.LinksQ) (p : V3) (m : Meas) (i j : Fin 2) :
    ∑ o : Out p m, outer (row L m.1 p o.1.1 o.2) i j =
      (((2 : ℝ) ^ ticks m.1 : ℝ) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  set A : Out p m → ℂ := fun o => row L m.1 p o.1.1 o.2 0 with hA
  set B : Out p m → ℂ := fun o => row L m.1 p o.1.1 o.2 1 with hB
  set c : ℝ := (2 : ℝ) ^ ticks m.1 with hc
  have hq : ∀ v : Num4, ∑ o : Out p m, Complex.normSq (vec v 0 * A o + vec v 1 * B o) = c * (weight v : ℝ) := by
    intro v
    rw [← readings_sum L p m v]
    exact Finset.sum_congr rfl (fun o _ => (reading_eq L m.1 p o.1.1 o.2 v).symm)
  have h0 : ∑ o : Out p m, Complex.normSq (A o) = c := by
    have h := hq e1
    rw [vec_zero, vec_one] at h
    simpa [e1, weight] using h
  have h1 : ∑ o : Out p m, Complex.normSq (B o) = c := by
    have h := hq e2
    rw [vec_zero, vec_one] at h
    simpa [e2, weight] using h
  have h2 : ∑ o : Out p m, Complex.normSq (A o + B o) = 2 * c := by
    have h := hq ⟨1, 0, 1, 0⟩
    rw [vec_zero, vec_one] at h
    simp [weight] at h
    linarith
  have h3 : ∑ o : Out p m, Complex.normSq (A o + Complex.I * B o) = 2 * c := by
    have h := hq ⟨1, 0, 0, 1⟩
    rw [vec_zero, vec_one] at h
    simp [weight] at h
    linarith
  have sre : ∑ o : Out p m, ((A o).re * (B o).re + (A o).im * (B o).im) = 0 := by
    have e : ∀ o, Complex.normSq (A o + B o) = Complex.normSq (A o) + Complex.normSq (B o) +
        2 * ((A o).re * (B o).re + (A o).im * (B o).im) := by
      intro o; simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
    rw [Finset.sum_congr rfl (fun o _ => e o), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, h0, h1] at h2
    linarith
  have sim : ∑ o : Out p m, ((A o).re * (B o).im - (A o).im * (B o).re) = 0 := by
    have e : ∀ o, Complex.normSq (A o + Complex.I * B o) = Complex.normSq (A o) + Complex.normSq (B o) -
        2 * ((A o).re * (B o).im - (A o).im * (B o).re) := by
      intro o; simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im]; ring
    rw [Finset.sum_congr rfl (fun o _ => e o), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, h0, h1] at h3
    linarith
  have cm : ∀ o, (star (A o) * B o).re = (A o).re * (B o).re + (A o).im * (B o).im := by
    intro o; rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have cmi : ∀ o, (star (A o) * B o).im = (A o).re * (B o).im - (A o).im * (B o).re := by
    intro o; rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have dm : ∀ o, (star (B o) * A o).re = (A o).re * (B o).re + (A o).im * (B o).im := by
    intro o; rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have dmi : ∀ o, (star (B o) * A o).im = -((A o).re * (B o).im - (A o).im * (B o).re) := by
    intro o; rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have selfi : ∀ w : ℂ, (star w * w).im = 0 := by
    intro w; rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  fin_cases i <;> fin_cases j
  · show ∑ o : Out p m, star (A o) * A o = (c : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    rw [Matrix.one_apply_eq, mul_one]
    apply Complex.ext
    · rw [Complex.re_sum, Complex.ofReal_re, ← h0]
      exact Finset.sum_congr rfl (fun o _ => re_star_mul_self (A o))
    · rw [Complex.im_sum, Complex.ofReal_im]
      exact Finset.sum_eq_zero (fun o _ => selfi (A o))
  · show ∑ o : Out p m, star (A o) * B o = (c : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    rw [Matrix.one_apply_ne (by decide), mul_zero]
    apply Complex.ext
    · rw [Complex.re_sum, Complex.zero_re, ← sre]
      exact Finset.sum_congr rfl (fun o _ => cm o)
    · rw [Complex.im_sum, Complex.zero_im, ← sim]
      exact Finset.sum_congr rfl (fun o _ => cmi o)
  · show ∑ o : Out p m, star (B o) * A o = (c : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    rw [Matrix.one_apply_ne (by decide), mul_zero]
    apply Complex.ext
    · rw [Complex.re_sum, Complex.zero_re, ← sre]
      exact Finset.sum_congr rfl (fun o _ => dm o)
    · rw [Complex.im_sum, Complex.zero_im, Finset.sum_congr rfl (fun o _ => dmi o), Finset.sum_neg_distrib,
        sim, neg_zero]
  · show ∑ o : Out p m, star (B o) * B o = (c : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    rw [Matrix.one_apply_eq, mul_one]
    apply Complex.ext
    · rw [Complex.re_sum, Complex.ofReal_re, ← h1]
      exact Finset.sum_congr rfl (fun o _ => re_star_mul_self (B o))
    · rw [Complex.im_sum, Complex.ofReal_im]
      exact Finset.sum_eq_zero (fun o _ => selfi (B o))


theorem coef_eq (t : ℕ) : (((1 : ℝ) / (2 : ℝ) ^ t : ℝ) : ℂ) * (((2 : ℝ) ^ t : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul]
  have h : (1 : ℝ) / (2 : ℝ) ^ t * (2 : ℝ) ^ t = 1 := by field_simp
  rw [h, Complex.ofReal_one]

theorem effOf_eq (L : APFOne.Quarter.LinksQ) (p : V3) (x : Eff p) :
    effOf L p x = fun i j => (((1 : ℝ) / (2 : ℝ) ^ ticks x.1.1 : ℝ) : ℂ) *
      (∑ o ∈ x.2, outer (row L x.1.1 p o.1.1 o.2)) i j := by
  funext i j
  simp only [effOf, APFTarget.msum_apply]

/-- (i) Every effect of the bridge is a positive contraction. -/
theorem effects_pos (L : APFOne.Quarter.LinksQ) (p : V3) (x : Eff p) :
    APFTarget.PosContraction (effOf L p x) := by
  have hc : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ ticks x.1.1 := by positivity
  refine ⟨?_, ?_⟩
  · rw [effOf_eq]
    exact pos_cmul (APFTarget.pos_sum _ _ (fun o _ => pos_outer _)) _ hc
  · have e : (1 - effOf L p x) = fun i j => (((1 : ℝ) / (2 : ℝ) ^ ticks x.1.1 : ℝ) : ℂ) *
        (∑ o ∈ x.2ᶜ, outer (row L x.1.1 p o.1.1 o.2)) i j := by
      funext i j
      rw [Matrix.sub_apply, APFTarget.msum_apply]
      simp only [effOf]
      have hs := row_sums L p x.1 i j
      rw [← Finset.sum_add_sum_compl x.2] at hs
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) i j =
          (((1 : ℝ) / (2 : ℝ) ^ ticks x.1.1 : ℝ) : ℂ) * ((((2 : ℝ) ^ ticks x.1.1 : ℝ) : ℂ) *
            (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
        rw [← mul_assoc, coef_eq, one_mul]
      rw [h1, ← hs]
      ring
    rw [e]
    exact pos_cmul (APFTarget.pos_sum _ _ (fun o _ => pos_outer _)) _ hc

/-- (iii) The effects of each measurement sum to one. -/
theorem meas_sum (L : APFOne.Quarter.LinksQ) (p : V3) (m : Meas) :
    (∑ o : Out p m, effOf L p ⟨m, {o}⟩) = 1 := by
  funext i j
  rw [APFTarget.msum_apply]
  have e : ∀ o : Out p m, effOf L p ⟨m, {o}⟩ i j =
      (((1 : ℝ) / (2 : ℝ) ^ ticks m.1 : ℝ) : ℂ) * outer (row L m.1 p o.1.1 o.2) i j := by
    intro o
    simp only [effOf, Finset.sum_singleton]
  rw [Finset.sum_congr rfl (fun o _ => e o), ← Finset.mul_sum, row_sums, ← mul_assoc, coef_eq, one_mul]

theorem pos_entry_sum {ι : Type} (s : Finset ι) (M : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ k ∈ s, APFTarget.Pos (M k)) : APFTarget.Pos (fun i j => ∑ k ∈ s, M k i j) := by
  have e : (fun i j => ∑ k ∈ s, M k i j) = ∑ k ∈ s, M k := by
    funext i j
    rw [APFTarget.msum_apply]
  rw [e]
  exact APFTarget.pos_sum s M h

/-- (ii) Every state of the bridge is a density matrix. -/
theorem states_density (s : Mix) : APFTarget.Density (rhoOf s) := by
  refine ⟨?_, ?_⟩
  · refine pos_entry_sum Finset.univ (fun k => fun i j =>
      ((((s.2.1 k).1 : ℝ) / (weight (s.2.1 k).2 : ℝ) : ℝ) : ℂ) * ket (vec (s.2.1 k).2) i j) (fun k _ => ?_)
    have hw := weight_pos _ (s.2.2.1 k).2
    have hq : (0 : ℝ) ≤ ((s.2.1 k).1 : ℝ) := by exact_mod_cast (s.2.2.1 k).1
    rw [ket_eq_outer]
    exact pos_cmul (pos_outer _) _ (div_nonneg hq hw.le)
  · unfold APFTarget.tr rhoOf
    rw [Finset.sum_comm]
    have e : ∀ k, ∑ i : Fin 2, ((((s.2.1 k).1 : ℝ) / (weight (s.2.1 k).2 : ℝ) : ℝ) : ℂ) *
        ket (vec (s.2.1 k).2) i i = (((s.2.1 k).1 : ℝ) : ℂ) := by
      intro k
      have hw := weight_pos _ (s.2.2.1 k).2
      rw [← Finset.mul_sum]
      have h2 : ∑ i : Fin 2, ket (vec (s.2.1 k).2) i i = ((weight (s.2.1 k).2 : ℝ) : ℂ) := by
        rw [Fin.sum_univ_two, ← normSq_vec]
        simp only [ket, Complex.star_def]
        rw [Complex.mul_conj, Complex.mul_conj]
        push_cast
        ring
      rw [h2, ← Complex.ofReal_mul]
      congr 1
      field_simp
    rw [Finset.sum_congr rfl (fun k _ => e k), ← Complex.ofReal_sum]
    have h1 : ∑ k, (((s.2.1 k).1 : ℚ) : ℝ) = 1 := by
      rw [show ∑ k, (((s.2.1 k).1 : ℚ) : ℝ) = ((∑ k, (s.2.1 k).1 : ℚ) : ℝ) from
        (map_sum (Rat.castHom ℝ) _ _).symm, s.2.2.2]
      simp
    rw [h1, Complex.ofReal_one]

theorem tr_mul2 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    APFTarget.tr (A * B) = A 0 0 * B 0 0 + A 0 1 * B 1 0 + A 1 0 * B 0 1 + A 1 1 * B 1 1 := by
  simp only [APFTarget.tr, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem prod_sums {K O : Type} (sK : Finset K) (sO : Finset O) (f : K → ℂ) (g : O → ℂ) (C : ℂ) :
    (∑ k ∈ sK, f k) * (C * ∑ o ∈ sO, g o) = ∑ k ∈ sK, ∑ o ∈ sO, C * (f k * g o) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun o _ => ?_)
  ring

/-- (iv) The world's weight of an effect on a state is the real part of the trace of their product. -/
theorem weight_trace (L : APFOne.Quarter.LinksQ) (p : V3) (s : Mix) (x : Eff p) :
    worldWeight L p s x = (APFTarget.tr (rhoOf s * effOf L p x)).re := by
  set W : Fin s.1 → ℝ := fun k => ((s.2.1 k).1 : ℝ) / (weight (s.2.1 k).2 : ℝ) with hW
  set C : ℝ := (1 : ℝ) / (2 : ℝ) ^ ticks x.1.1 with hC
  set u : Fin s.1 → Fin 2 → ℂ := fun k => vec (s.2.1 k).2 with hu
  set a : Out p x.1 → Fin 2 → ℂ := fun o => row L x.1.1 p o.1.1 o.2 with ha
  have hrho : ∀ i j, rhoOf s i j = ∑ k, (W k : ℂ) * ket (u k) i j := fun i j => rfl
  have heff : ∀ i j, effOf L p x i j = (C : ℂ) * ∑ o ∈ x.2, outer (a o) i j := fun i j => rfl
  rw [tr_mul2]
  simp only [hrho, heff, prod_sums]
  simp only [← Finset.sum_add_distrib]
  have key : ∀ k o, (C : ℂ) * ((W k : ℂ) * ket (u k) 0 0 * outer (a o) 0 0) +
      (C : ℂ) * ((W k : ℂ) * ket (u k) 0 1 * outer (a o) 1 0) +
      (C : ℂ) * ((W k : ℂ) * ket (u k) 1 0 * outer (a o) 0 1) +
      (C : ℂ) * ((W k : ℂ) * ket (u k) 1 1 * outer (a o) 1 1) =
      ((C * W k * Complex.normSq (u k 0 * a o 0 + u k 1 * a o 1) : ℝ) : ℂ) := by
    intro k o
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [ket, outer, map_add, map_mul, Complex.star_def]
    ring
  simp only [key]
  rw [Complex.re_sum]
  simp only [Complex.re_sum, Complex.ofReal_re]
  unfold worldWeight
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hw := weight_pos _ (s.2.2.1 k).2
  have hr : ∑ o ∈ x.2, (reading L x.1.1 p o.1.1 o.2 (s.2.1 k).2 : ℝ) =
      ∑ o ∈ x.2, Complex.normSq (u k 0 * a o 0 + u k 1 * a o 1) := by
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [reading_eq]
  rw [hr, ← Finset.mul_sum]
  simp only [hW, hC]
  field_simp


/-- The bridge's representation at `p`, on a carrier of rank two. -/
theorem the_bridge_at_a_place_meets_items_i_to_iv (L : APFOne.Quarter.LinksQ) (p : V3) :
    ∃ R : APFTarget.SoundRep (bridge L p), R.n = 2 :=
  ⟨{ n := 2
     ρ := rhoOf
     e := effOf L p
     effects_pos := effects_pos L p
     states_density := states_density
     meas_sum := fun m => meas_sum L p m
     weight_trace := fun s x => weight_trace L p s x }, rfl⟩

/-- So the bridge at every place meets Paper 5's sound target. -/
theorem the_bridge_at_every_place_meets_the_sound_target (L : APFOne.Quarter.LinksQ) (p : V3) :
    APFTarget.SoundTarget (bridge L p) :=
  let ⟨R, _⟩ := the_bridge_at_a_place_meets_items_i_to_iv L p
  ⟨R⟩

/-- And one rank serves every place: KRank holds for the family of the bridges at all places. -/
theorem one_rank_for_the_bridges_at_every_place (L : APFOne.Quarter.LinksQ) :
    ∃ R : ∀ p : V3, APFTarget.SoundRep (bridge L p), APFTarget.KRank R :=
  ⟨fun p => { n := 2
              ρ := rhoOf
              e := effOf L p
              effects_pos := effects_pos L p
              states_density := states_density
              meas_sum := fun m => meas_sum L p m
              weight_trace := fun s x => weight_trace L p s x }, ⟨2, fun _ => rfl⟩⟩

/-- In particular, for the world of record's links, the tube form. -/
theorem under_the_tube_form_the_bridge_at_every_place_meets_the_sound_target_with_one_rank :
    (∀ p : V3, APFTarget.SoundTarget (bridge APFOne.TubeForm.tubeFormLinks p)) ∧
    ∃ R : ∀ p : V3, APFTarget.SoundRep (bridge APFOne.TubeForm.tubeFormLinks p), APFTarget.KRank R :=
  ⟨fun p => the_bridge_at_every_place_meets_the_sound_target _ p, one_rank_for_the_bridges_at_every_place _⟩

end APFBridge

/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 318, 2026-11-30; not gated, not reviewed)
name: APFOne_from_every_start_a_helpers_walk_home_ends_at_any_context_and_place_with_one_weight_above_nought_and_every_other_number_stays
title: From every start, a helper's walk home ends at any context and place, with one weight above nought from every
 start, and every other number stays
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 18:52 Pacific: "Proceed". Sib's MSG_319 (18:52), the exact form her
 theorem of 18:52 (APFSib.WalkHomeThm) asks of the walk home. This seat's plan for the walk home (NOTE of 15:57),
 steps W4 and the composing. Pass 315 (stopExp, numWalk, holdPol; out_of_measure, the first coordinate reaches any
 value), pass 316 (walkThen, tellGood, onHelper; walk_weight and its steps), pass 317 (inDisc, roundPot; the other
 two coordinates come near), this pass's Def (comp, homePol, atHome, dist1, pend, homeMeasure). Sib's helper
 programs (PFormAt, form_congr, form_act, form_ret) and pass 297's quarter word tables.
status: THEOREMS, from the files named.
statement:
 1. miss_all, miss_next: the quarter word's branches 16 to 31 are misses from every context; a miss keeps the place,
    flips the way and moves to the next context.
 2. measure_miss, measure_x: the measure of steps left falls on a miss where the x-reading's axis agrees and the
    situation is not home, and on the x-reading's step toward home where that axis is off.
 3. home_out: off home, the choice homePol has branches of weight at least a third each home or with a lower measure.
 4. measure_near, home_from_near: where the first coordinate is P's and the other two are less than ten from P's,
    the measure is below 57, so the way home stopped at home is home after 57 steps with weight at least (1/3)^57.
 5. walk_weight_all: pass 316's walk_weight, with every number other than the walker staying and a property of the
    walker's end on the paths told good carried through.
 6. tellGood_form_all, stopExp_congr_on, tab2_x, x_kept, ind_nonneg: the end told whether it is good, as a form with
    every number staying; stopped expectations agree on a set the walk keeps; holding the first axis keeps the first
    coordinate; an indicator is at least nought.
 7. the_walk_home: for helper 2 or 3 of a world whose instrument 1 is the x-reading and instrument 2 the quarter
    word, under any meeting rule, for every context c and place P, there are a weight η above nought and one program
    such that from every situation its form has paths told good that end with the helper at c and P, every other
    number staying, weighing at least η of every start. The program holds the second axis until the first coordinate
    is P's (pass 315), then holds the first axis until the other two are near (pass 317), then takes the way home,
    each stage with steps and levels read from where it starts; η = (1/3)^57 / 4.
note: Statement 7 is the hypothesis of Sib's theorem of 18:52 with her sem and oneWorldMeets, as this pass's second
 Thm file shows. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheWayHomeTheCoordinateAlongAnAxisTheChoiceOfTheQuarterWordWhereTheXReadingsAxisAgreesBeingHomeAndTheMeasureOfStepsLeft
import Theorems.Thm_APFOne_a_helpers_walk_as_a_helper_program_puts_on_its_good_ends_the_stopped_walks_weight_so_holding_one_axis_its_first_coordinate_reaches_any_value
import Theorems.Thm_APFOne_holding_the_first_axis_the_rounds_potential_is_kept_on_average_off_a_disc_so_a_numbers_other_two_coordinates_come_near_with_weight_as_near_one_as_asked

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.CZResourceThm APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm
  APFSib.ResRetry APFSib.HelperProg APFSib.HelperProgThm APFOne.Walks APFOne.WalkProg APFOne.WalkThm APFOne.WalkProgThm
  APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFOne.Plane APFOne.PlaneThm
  APFOne.Home

namespace APFOne.HomeThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

section WayHome

theorem miss_all (c : Fin 3) (j : Fin 32) (hj : 16 ≤ j.val) : (qwBranch c j).1 = false := by
  revert c j; decide

theorem miss_next (y : Sit) (j : Fin 32) (hj : 16 ≤ j.val) : quarterNext y j = (!y.1, y.2.1 + 1, y.2.2) := by
  unfold quarterNext
  rw [if_neg (by rw [miss_all _ j hj]; decide)]

theorem measure_miss (c : Fin 3) (P : V3) (b : Bool) (k : Fin 3) (p : V3)
    (hy : atHome c P (b, k, p) = false) (ha : Home.comp (k + 1) p = Home.comp (k + 1) P) :
    homeMeasure c P (!b, k + 1, p) < homeMeasure c P (b, k, p) := by
  have hc := c.isLt
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  simp only [atHome, decide_eq_false_iff_not, Fin.ext_iff] at hy
  rcases hk with rfl | rfl | rfl <;>
    simp [homeMeasure, pend, dist1, Home.comp] at ha hy ⊢ <;> split_ifs <;> omega

theorem measure_x (c : Fin 3) (P : V3) (b : Bool) (k : Fin 3) (p : V3)
    (ha : Home.comp (k + 1) p ≠ Home.comp (k + 1) P) :
    (Home.comp (k + 1) p < Home.comp (k + 1) P →
      homeMeasure c P (b, k + 1, ahead (k + 1) p) < homeMeasure c P (b, k, p)) ∧
    (Home.comp (k + 1) P < Home.comp (k + 1) p →
      homeMeasure c P (b, k + 1, behind (k + 1) p) < homeMeasure c P (b, k, p)) := by
  have hc := c.isLt
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl <;>
    simp [homeMeasure, pend, dist1, Home.comp, ahead, behind] at ha ⊢ <;>
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> split_ifs <;> omega

theorem home_out (c : Fin 3) (P : V3) (y : Sit) (hy : atHome c P y = false) :
    ∃ S : Finset (Fin 32), (1 / 3 : ℝ) ≤ ∑ j ∈ S, (numWalk (homePol P)).w y j ∧
      ∀ j ∈ S, atHome c P ((numWalk (homePol P)).nx y j) = true ∨
        homeMeasure c P ((numWalk (homePol P)).nx y j) < homeMeasure c P y := by
  obtain ⟨b, k, p⟩ := y
  by_cases ha : Home.comp (k + 1) p = Home.comp (k + 1) P
  · have hp : homePol P (b, k, p) = true := by simp [homePol, ha]
    refine ⟨Finset.univ.filter (fun j : Fin 32 => 16 ≤ j.val), ?_, ?_⟩
    · simp [Finset.sum_filter, Fin.sum_univ_succ, numWalk, hp]; norm_num
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      right
      have hq : (numWalk (homePol P)).nx (b, k, p) j = (!b, k + 1, p) := by
        simp only [numWalk, hp, if_true]
        exact miss_next (b, k, p) j hj
      rw [hq]
      exact measure_miss c P b k p hy ha
  · have hp : homePol P (b, k, p) = false := by simp [homePol, ha]
    obtain ⟨hA, hB⟩ := measure_x c P b k p ha
    rcases lt_or_gt_of_ne ha with h | h
    · refine ⟨{0}, ?_, ?_⟩
      · simp [numWalk, hp]; norm_num
      · intro j hj
        simp only [Finset.mem_singleton] at hj
        subst hj
        right
        simpa [numWalk, hp] using hA h
    · refine ⟨{1}, ?_, ?_⟩
      · simp [numWalk, hp]; norm_num
      · intro j hj
        simp only [Finset.mem_singleton] at hj
        subst hj
        right
        simpa [numWalk, hp] using hB h

theorem measure_near (c : Fin 3) (P : V3) (y : Sit) (hx : y.2.2.x = P.x)
    (hd : (y.2.2.y - P.y) ^ 2 + (y.2.2.z - P.z) ^ 2 < 100) : homeMeasure c P y < 57 := by
  obtain ⟨b, k, p⟩ := y
  simp only at hx hd
  have h1 : -9 ≤ p.y - P.y ∧ p.y - P.y ≤ 9 := by
    constructor <;> nlinarith [sq_nonneg (p.z - P.z), sq_nonneg (p.y - P.y + 10), sq_nonneg (p.y - P.y - 10)]
  have h2 : -9 ≤ p.z - P.z ∧ p.z - P.z ≤ 9 := by
    constructor <;> nlinarith [sq_nonneg (p.y - P.y), sq_nonneg (p.z - P.z + 10), sq_nonneg (p.z - P.z - 10)]
  have hpend : pend c P (b, k, p) ≤ 2 := by
    unfold pend
    split_ifs <;> omega
  unfold homeMeasure dist1
  simp only at hpend ⊢
  omega

theorem home_from_near (c : Fin 3) (P : V3) (y : Sit) (hx : y.2.2.x = P.x)
    (hd : (y.2.2.y - P.y) ^ 2 + (y.2.2.z - P.z) ^ 2 < 100) :
    (1 / 3 : ℝ) ^ 57 ≤ stopExp (numWalk (homePol P)) (atHome c P) (ind (atHome c P)) 57 y := by
  cases hs : atHome c P y with
  | true =>
    rw [stopExp_of_stop _ _ _ _ hs]
    simp only [ind, hs, if_true]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  | false =>
    exact out_of_measure (numWalk (homePol P)) (atHome c P) (numWalk_nonneg _) (homeMeasure c P) (1 / 3)
      (by norm_num) (by norm_num) (fun z hz => home_out c P z hz) 57 y hs (measure_near c P y hx hd)

end WayHome

section Composed

theorem walk_weight_all (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (meets : Sit → Sit → Bool) (pol stop : Sit → Bool) (i : Fin 4) (hi : i = 2 ∨ i = 3)
    (Q : HProg sem meets Bool) (f : Sit → ℝ) (G : Sit → Prop)
    (hQ : ∀ s : Fin 4 → Sit, ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Bool) (endS : ι → Fin 4 → Sit) (K : ι → M4),
      PFormAt Q s ι tag endS K ∧ (∀ p j, j ≠ i → endS p j = s j) ∧ (∀ p, tag p = true → G (endS p i)) ∧
      ∀ v, f (s i) * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0)
    (n : ℕ) (s : Fin 4 → Sit) :
    ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Bool) (endS : ι → Fin 4 → Sit) (K : ι → M4),
      PFormAt (walkThen sem meets pol stop i Q n) s ι tag endS K ∧ (∀ p j, j ≠ i → endS p j = s j) ∧
      (∀ p, tag p = true → G (endS p i)) ∧
      ∀ v, stopExp (numWalk pol) stop f n (s i) * startWeight v ≤
        ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0 := by
  induction n generalizing s with
  | zero => exact hQ s
  | succ n ih =>
    choose ι hι tag endS K hF hS hG hW using ih
    by_cases hst : stop (s i) = true
    · obtain ⟨ι0, h0, tag0, endS0, K0, hF0, hS0, hG0, hW0⟩ := hQ s
      refine ⟨ι0, h0, tag0, endS0, K0, form_congr _ _ s (fun kc => ?_) _ _ _ _ hF0, hS0, hG0, fun v => ?_⟩
      · rw [walkThen_succ, if_pos hst]
      · rw [stopExp_succ, if_pos hst]; exact hW0 v
    · have hst' : stop (s i) = false := by simpa using hst
      have hstay : ∀ (a : Fin 4) (j : Fin (sem (s i) a).n) (p : ι (Function.update s i ((sem (s i) a).next j)))
          (m : Fin 4), m ≠ i → endS _ p m = s m := by
        intro a j p m hm
        rw [hS _ p m hm, Function.update_of_ne hm]
      have hsum : ∀ (a : Fin 4) (v : Fin 2 × Fin 2 → ℂ),
          ∑ j : Fin (sem (s i) a).n, stopExp (numWalk pol) stop f n ((sem (s i) a).next j) *
            startWeight (onHelper i ((sem (s i) a).K j) *ᵥ v) ≤
          ∑ x : (Σ j : Fin (sem (s i) a).n, ι (Function.update s i ((sem (s i) a).next j))),
            if tag _ x.2 = true then startWeight ((K _ x.2 * onHelper i ((sem (s i) a).K x.1)) *ᵥ v) else 0 := by
        intro a v
        rw [Fintype.sum_sigma]
        refine Finset.sum_le_sum (fun j _ => ?_)
        have := hW (Function.update s i ((sem (s i) a).next j)) (onHelper i ((sem (s i) a).K j) *ᵥ v)
        rw [Function.update_self] at this
        refine this.trans (le_of_eq (Finset.sum_congr rfl (fun p _ => ?_)))
        rw [Matrix.mulVec_mulVec]
      by_cases hp : pol (s i) = true
      · refine ⟨Σ j : Fin (sem (s i) 2).n, ι (Function.update s i ((sem (s i) 2).next j)), inferInstance,
          fun x => tag _ x.2, fun x => endS _ x.2, fun x => K _ x.2 * onHelper i ((sem (s i) 2).K x.1),
          form_congr _ _ s (fun kc => by rw [walkThen_succ, if_neg hst, if_pos hp]) _ _ _ _
            (form_act i (fun _ => (2 : Fin 4)) (fun _ _ => walkThen sem meets pol stop i Q n) s
              (fun j => onHelper i ((sem (s i) 2).K j)) (fun j => onWay4_helper i hi _) _ _ _ _
              (fun j => hF _)), fun x m hm => hstay 2 x.1 x.2 m hm, fun x hx => hG _ x.2 hx, fun v => ?_⟩
        refine le_trans (le_of_eq ?_) (hsum 2 v)
        rw [step_q sem h2 i hi, stopExp_succ, if_neg (by simp [hst'])]
        exact congrArg (· * startWeight v) (numWalk_step_q pol _ _ hp)
      · have hp' : pol (s i) = false := by simpa using hp
        refine ⟨Σ j : Fin (sem (s i) 1).n, ι (Function.update s i ((sem (s i) 1).next j)), inferInstance,
          fun x => tag _ x.2, fun x => endS _ x.2, fun x => K _ x.2 * onHelper i ((sem (s i) 1).K x.1),
          form_congr _ _ s (fun kc => by rw [walkThen_succ, if_neg hst, if_neg hp]) _ _ _ _
            (form_act i (fun _ => (1 : Fin 4)) (fun _ _ => walkThen sem meets pol stop i Q n) s
              (fun j => onHelper i ((sem (s i) 1).K j)) (fun j => onWay4_helper i hi _) _ _ _ _
              (fun j => hF _)), fun x m hm => hstay 1 x.1 x.2 m hm, fun x hx => hG _ x.2 hx, fun v => ?_⟩
        refine le_trans (le_of_eq ?_) (hsum 1 v)
        rw [step_x sem h1 i hi, stopExp_succ, if_neg (by simp [hst'])]
        exact congrArg (· * startWeight v) (numWalk_step_x pol _ _ hp')

theorem tellGood_form_all (sem : (s : Sit) → Fin 4 → Inst Sit) (meets : Sit → Sit → Bool) (good : Sit → Bool)
    (G : Sit → Prop) (hG : ∀ y, good y = true → G y) (i : Fin 4) (s : Fin 4 → Sit) :
    ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Bool) (endS : ι → Fin 4 → Sit) (K : ι → M4),
      PFormAt (tellGood sem meets good i) s ι tag endS K ∧ (∀ p j, j ≠ i → endS p j = s j) ∧
      (∀ p, tag p = true → G (endS p i)) ∧
      ∀ v, ind good (s i) * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0 := by
  refine ⟨Unit, inferInstance, fun _ => good (s i), fun _ => s, fun _ => 1,
    form_congr _ _ s (fun kc => rfl) _ _ _ _ (form_ret (good (s i)) s), fun _ _ _ => rfl,
    fun _ h => hG _ h, fun v => ?_⟩
  simp only [ind, Finset.univ_unique, Finset.sum_singleton, Matrix.one_mulVec]
  split_ifs <;> simp

theorem stopExp_congr_on {X : Type} (W : Walk X) (stop : X → Bool) (S : X → Prop)
    (hS : ∀ x, S x → ∀ j, S (W.nx x j)) (f g : X → ℝ) (hfg : ∀ x, S x → f x = g x) :
    ∀ (k : ℕ) (x : X), S x → stopExp W stop f k x = stopExp W stop g k x := by
  intro k
  induction k with
  | zero => intro x hx; exact hfg x hx
  | succ k ih =>
    intro x hx
    rw [stopExp_succ, stopExp_succ]
    split_ifs
    · exact hfg x hx
    · exact Finset.sum_congr rfl (fun j _ => by rw [ih _ (hS x hx j)])

theorem tab2_x : ∀ j : Fin 32, j.val < 16 → (qwBranch 2 j).2.2.1.x = 0 := by decide

theorem x_kept (y : Sit) (j : Fin 32) : ((numWalk (holdPol 0)).nx y j).2.2.x = y.2.2.x := by
  obtain ⟨b, k, p⟩ := y
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · simp [numWalk, holdPol]; split_ifs <;> simp [ahead, behind]
  · simp [numWalk, holdPol]; split_ifs <;> simp [ahead, behind]
  · simp only [numWalk, holdPol, show decide ((2 : Fin 3) = 0 + 2) = true from rfl, if_true]
    rw [qnext2]
    split_ifs with hj
    · simp [APFOne.TubeForm.vadd, tab2_x j hj]
    · rfl

theorem ind_nonneg {X : Type} (b : X → Bool) (x : X) : 0 ≤ ind b x := by
  unfold ind; split_ifs <;> norm_num

/-- **The walk home.** For helper 2 or 3, every context `c` and place `P`: one program, and one weight above nought,
such that from every situation the program has a form whose paths told good end with the helper at `c` and `P`,
whose every other number stays where it was, and whose paths told good weigh at least that weight of every start. -/
theorem the_walk_home (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (meets : Sit → Sit → Bool) (i : Fin 4) (hi : i = 2 ∨ i = 3) (c : Fin 3) (P : V3) :
    ∃ (η : ℝ) (W : HProg sem meets Bool), 0 < η ∧ ∀ s : Fin 4 → Sit, ∃ (ι : Type) (_ : Fintype ι)
      (tag : ι → Bool) (endS : ι → Fin 4 → Sit) (K : ι → M4), PFormAt W s ι tag endS K ∧
      (∀ p j, j ≠ i → endS p j = s j) ∧ (∀ p, tag p = true → (endS p i).2 = (c, P)) ∧
      ∀ v, η * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0 := by
  have hsw := APFOne.ChainThm.sw_nonneg
  -- the end told good is home
  have hG : ∀ y : Sit, atHome c P y = true → y.2 = (c, P) := by
    intro y hy
    simp only [atHome, decide_eq_true_eq] at hy
    obtain ⟨e1, e2, e3, e4⟩ := hy
    exact Prod.ext e1 (V3.ext e2 e3 e4)
  -- stage C: from near home, the way home
  set QC := walkThen sem meets (homePol P) (atHome c P) i (tellGood sem meets (atHome c P) i) 57 with hQC
  set gC : Sit → ℝ := fun y => (1 / 3 : ℝ) ^ 57 * ind (fun y => decide (y.2.2.x = P.x) && inDisc P.y P.z y) y
    with hgC
  have hC : ∀ s : Fin 4 → Sit, ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Bool) (endS : ι → Fin 4 → Sit)
      (K : ι → M4), PFormAt QC s ι tag endS K ∧ (∀ p j, j ≠ i → endS p j = s j) ∧
      (∀ p, tag p = true → (endS p i).2 = (c, P)) ∧
      ∀ v, gC (s i) * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0 := by
    intro s
    obtain ⟨ι, hι, tag, endS, K, hF, hS, hT, hW⟩ := walk_weight_all sem h1 h2 meets (homePol P) (atHome c P) i hi
      (tellGood sem meets (atHome c P) i) (ind (atHome c P)) (fun y => y.2 = (c, P))
      (tellGood_form_all sem meets (atHome c P) _ hG i) 57 s
    refine ⟨ι, hι, tag, endS, K, hF, hS, hT, fun v => le_trans (mul_le_mul_of_nonneg_right ?_ (hsw v)) (hW v)⟩
    simp only [hgC, ind]
    split_ifs with hn
    · simp only [Bool.and_eq_true, decide_eq_true_eq, inDisc] at hn
      simpa using home_from_near c P (s i) hn.1 hn.2
    · simpa using stopExp_nonneg (numWalk (homePol P)) (atHome c P) (numWalk_nonneg _) _ (ind_nonneg _) 57 (s i)
  -- stage B: holding the first axis, into the disc
  choose RB nB hRB using fun y => the_other_two_coordinates_come_near P.y P.z y (1 / 2) (by norm_num)
  set QB : HProg sem meets Bool := fun kc s => walkThen sem meets (holdPol 0)
    (fun y => inDisc P.y P.z y || decide (RB (s i) ≤ roundPot P.y P.z y)) i QC (nB (s i)) kc s with hQB
  set gB : Sit → ℝ := fun y => (1 / 3 : ℝ) ^ 57 * (1 / 2) * ind (fun y => decide (y.2.2.x = P.x)) y with hgB
  have hB : ∀ s : Fin 4 → Sit, ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Bool) (endS : ι → Fin 4 → Sit)
      (K : ι → M4), PFormAt QB s ι tag endS K ∧ (∀ p j, j ≠ i → endS p j = s j) ∧
      (∀ p, tag p = true → (endS p i).2 = (c, P)) ∧
      ∀ v, gB (s i) * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0 := by
    intro s
    obtain ⟨ι, hι, tag, endS, K, hF, hS, hT, hW⟩ := walk_weight_all sem h1 h2 meets (holdPol 0)
      (fun y => inDisc P.y P.z y || decide (RB (s i) ≤ roundPot P.y P.z y)) i hi QC gC (fun y => y.2 = (c, P))
      hC (nB (s i)) s
    refine ⟨ι, hι, tag, endS, K, form_congr _ _ s (fun kc => rfl) _ _ _ _ hF, hS, hT,
      fun v => le_trans (mul_le_mul_of_nonneg_right ?_ (hsw v)) (hW v)⟩
    have hgC0 : ∀ y, 0 ≤ gC y := fun y => mul_nonneg (by positivity) (ind_nonneg _ _)
    by_cases hx : (s i).2.2.x = P.x
    · have e : stopExp (numWalk (holdPol 0)) (fun y => inDisc P.y P.z y || decide (RB (s i) ≤ roundPot P.y P.z y))
          gC (nB (s i)) (s i) = stopExp (numWalk (holdPol 0))
            (fun y => inDisc P.y P.z y || decide (RB (s i) ≤ roundPot P.y P.z y))
            (fun y => (1 / 3 : ℝ) ^ 57 * ind (inDisc P.y P.z) y + 0 * ind (inDisc P.y P.z) y) (nB (s i)) (s i) := by
        refine stopExp_congr_on _ _ (fun y => y.2.2.x = P.x) (fun y hy j => (x_kept y j).trans hy) _ _
          (fun y hy => ?_) _ _ hx
        simp only [hgC, ind, hy, decide_true, Bool.true_and]
        ring
      rw [e, stopExp_lin]
      have := hRB (s i)
      simp only [hgB, ind, hx, decide_true, if_true]
      nlinarith [show (0 : ℝ) < (1 / 3) ^ 57 by positivity]
    · simp only [hgB, ind, hx, decide_false, Bool.false_eq_true, if_false, mul_zero]
      exact stopExp_nonneg _ _ (numWalk_nonneg _) _ hgC0 _ _
  -- stage A: holding the second axis, the first coordinate to P's
  choose RA nA hRA using fun y => the_first_coordinate_reaches_any_value P.x y (1 / 2) (by norm_num)
  refine ⟨(1 / 3 : ℝ) ^ 57 * (1 / 2) * (1 / 2), fun kc s => walkThen sem meets (holdPol 1)
    (fun y => decide (y.2.2.x = P.x) || decide (RA (s i) ≤ |((y.2.2.x - P.x : ℤ) : ℝ)|)) i QB (nA (s i)) kc s,
    by positivity, fun s => ?_⟩
  obtain ⟨ι, hι, tag, endS, K, hF, hS, hT, hW⟩ := walk_weight_all sem h1 h2 meets (holdPol 1)
    (fun y => decide (y.2.2.x = P.x) || decide (RA (s i) ≤ |((y.2.2.x - P.x : ℤ) : ℝ)|)) i hi QB gB
    (fun y => y.2 = (c, P)) hB (nA (s i)) s
  refine ⟨ι, hι, tag, endS, K, form_congr _ _ s (fun kc => rfl) _ _ _ _ hF, hS, hT,
    fun v => le_trans (mul_le_mul_of_nonneg_right ?_ (hsw v)) (hW v)⟩
  have e : stopExp (numWalk (holdPol 1))
      (fun y => decide (y.2.2.x = P.x) || decide (RA (s i) ≤ |((y.2.2.x - P.x : ℤ) : ℝ)|)) gB (nA (s i)) (s i) =
      (1 / 3 : ℝ) ^ 57 * (1 / 2) * stopExp (numWalk (holdPol 1))
        (fun y => decide (y.2.2.x = P.x) || decide (RA (s i) ≤ |((y.2.2.x - P.x : ℤ) : ℝ)|))
        (ind (fun y => decide (y.2.2.x = P.x))) (nA (s i)) (s i) +
      0 * stopExp (numWalk (holdPol 1))
        (fun y => decide (y.2.2.x = P.x) || decide (RA (s i) ≤ |((y.2.2.x - P.x : ℤ) : ℝ)|))
        (ind (fun y => decide (y.2.2.x = P.x))) (nA (s i)) (s i) := by
    have hf : gB = fun y => (1 / 3 : ℝ) ^ 57 * (1 / 2) * ind (fun y => decide (y.2.2.x = P.x)) y +
        0 * ind (fun y => decide (y.2.2.x = P.x)) y := by
      funext y
      simp only [hgB]
      ring
    rw [hf, stopExp_lin]
  rw [e]
  have := hRA (s i)
  nlinarith [show (0 : ℝ) < (1 / 3) ^ 57 by positivity]

end Composed

end APFOne.HomeThm

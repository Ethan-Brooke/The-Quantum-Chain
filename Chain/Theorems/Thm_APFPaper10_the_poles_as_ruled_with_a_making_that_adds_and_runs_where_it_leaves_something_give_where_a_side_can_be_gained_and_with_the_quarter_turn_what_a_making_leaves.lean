/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-04; not gated, not reviewed; first built beside the tree, carried into it by pass 365 with only its imports and this line changed)
name: APFPaper10_the_poles_as_ruled_with_a_making_that_adds_and_runs_where_it_leaves_something_give_where_a_side_can_be_gained_and_with_the_quarter_turn_what_a_making_leaves
title: The poles as ruled, with a making that adds and runs where it leaves something, give where a side can be gained; with the quarter turn they give what a making leaves; so pass 358's two readings P and W are theorems
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 4 December, 10:31 Pacific: "this is pogress. now ;lets derive the teo
 open pieces". A direction; not a ruling. The two open pieces are pass 358's readings P (the poles as exhaustive)
 and W (the weight a making leaves on the side it gains is fixed by what was counted). Rulings used, as recorded:
 19 November 05:56 HST (u and -u are a mark's two own places, where one two-sided reading is certain and where it
 is impossible), used AS WORDED, at the two poles only; 20 November 13:28 HST (straight after a side is gained,
 the other side of that mark cannot be gained); and those of pass 358 (14:11, 17:48). The four conditions of E-B3
 (pass 270, 28 November) on the grid world's making: (1) it adds; (4) it leaves something where its side is open,
 with its fact that the making is nought exactly where its side is not open. Paper 5 Supplement v7.33 line 1698
 (the poles are points of the carrier W_A), as the record of 05:56 cites it. Pass 358
 (APFPaper10.CountsNowAreAllTheTests) for the result on K3's carrier.
status: Theorems on what is held at a mark: K3's two components with a third part F of any kind that is a real
 module, so that what is held adds. Taken as hypotheses, and named:
 (L) a making adds and scales, over everything held at the mark, the third part included (E-B3's condition 1);
 (R0) a making runs exactly where it leaves something (E-B3's condition 4 with its fact 1);
 (Q) the poles are places of the two components: at -u, where only the second component is held, side a cannot
     be gained whatever else is held, and at u likewise for side b (Paper 5 puts u in W_A);
 (Jm) a making goes with the common quarter turn, on its own side's unit (the making's twin of the ruling of
     13:28 that a way's carrying goes with the quarter turn).
 05:56 is used only at the two poles, as it is worded. The reading of pass 358 that the poles are the only places
 is not used: it is proved (statement 2). Nothing is derived from the six inputs.
statement: in words.
 1. With L, R0 and the poles ruling at -u (Q): the making of side a reads nothing but the first component.
    Whatever else is held, it acts as it acts on the first component alone.
 2. P, PROVED. With the poles ruling at u as well: side a can be gained exactly where the first component's count
    is not nought, whatever else is held. The same for side b and the second component.
 3. W, PROVED. With 13:28, L and Jm: the making of side a leaves nothing on the other side, and the count it leaves
    on side a is one fixed number times the count of the first component before it. The same for side b.
 4. On K3's carrier with B01 read over words (pass 358): under 14:11, 13:28, the poles ruling as worded, L, R0, Q
    and Jm, two held things are one object exactly when a common turn carries the one's two components to the
    other's, where the first component costs something. The third part is not held. P and W are not taken.
 5. The hypotheses can all be met: the making that keeps one component and drops the rest, run where the kept
    component is not nought, meets L, R0, the poles as ruled, 13:28 and Jm.
what moves: pass 358's P and W are proved. In their place stand L, R0, Q and Jm. Of these, L over the third
 part and Q are where a third part is kept from acting: a making that adds, and that cannot run at a pole whatever
 else is held, cannot read the third part anywhere.
not shown: L, R0, Q, Jm. That makings at a mark add over everything held there is a reading of E-B3's condition 1;
 that what is held at a mark is a real module is a reading of "numbers add where ways meet". Other marks, two tied
 things, releases. That the counts now are K3's continuation profile. How often a side is gained: nothing here
 gives a chance. The carrier gap is not narrowed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper10_with_B01_over_words_of_carrying_on_and_makings_the_ruling_of_14_11_the_poles_and_the_ruling_of_13_28_make_the_counts_now_at_a_mark_all_the_tests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFPaper10.ThePolesAsRuled

open APFPaper10.HeldQuotients APFPaper5.K3

/-- 1 and 2 for side a: the making reads nothing but the first component, and side a can be gained exactly
where the first component's count is not nought. -/
theorem side_a_can_be_gained_exactly_where_the_first_count_is_not_nought {F : Type*} [AddCommGroup F] [Module ℝ F]
    (M : Held2 × F → Held2 × F) (run : Held2 × F → Prop)
    (hadd : ∀ (h h' : Held2) (f f' : F),
      M (add2 h h', f + f') = (add2 (M (h, f)).1 (M (h', f')).1, (M (h, f)).2 + (M (h', f')).2))
    (hrun : ∀ x : Held2 × F, run x ↔ M x ≠ ((⟨0, 0, 0, 0⟩ : Held2), (0 : F)))
    (hu : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → run (⟨x, y, 0, 0⟩, 0))
    (hv : ∀ (x y : ℝ) (f : F), (x ≠ 0 ∨ y ≠ 0) → ¬ run (⟨0, 0, x, y⟩, f)) :
    (∀ (h : Held2) (f : F), M (h, f) = M (⟨h.a1, h.a2, 0, 0⟩, 0)) ∧
    (∀ (h : Held2) (f : F), run (h, f) ↔ recA h ≠ 0) := by
  have hnz : ∀ (x y : ℝ) (f : F), (x ≠ 0 ∨ y ≠ 0) → M (⟨0, 0, x, y⟩, f) = (⟨0, 0, 0, 0⟩, 0) := by
    intro x y f hxy
    by_contra hne
    exact hv x y f hxy ((hrun _).mpr hne)
  have hz : ∀ (x y : ℝ) (f : F), M (⟨0, 0, x, y⟩, f) = (⟨0, 0, 0, 0⟩, 0) := by
    intro x y f
    by_cases hxy : x ≠ 0 ∨ y ≠ 0
    · exact hnz x y f hxy
    · push Not at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      have e : ((⟨0, 0, 0, 0⟩ : Held2), f) = (add2 ⟨0, 0, 1, 0⟩ ⟨0, 0, -1, 0⟩, f + 0) := by
        refine Prod.ext ?_ (by simp)
        apply Held2.ext <;> simp [add2]
      rw [e, hadd, hnz 1 0 f (Or.inl one_ne_zero), hnz (-1) 0 0 (Or.inl (by norm_num))]
      refine Prod.ext ?_ (by simp)
      apply Held2.ext <;> simp [add2]
  have hsplit : ∀ (h : Held2) (f : F), M (h, f) = M (⟨h.a1, h.a2, 0, 0⟩, 0) := by
    intro h f
    have e : (h, f) = (add2 ⟨h.a1, h.a2, 0, 0⟩ ⟨0, 0, h.b1, h.b2⟩, (0 : F) + f) := by
      refine Prod.ext ?_ (by simp)
      apply Held2.ext <;> simp [add2]
    rw [e, hadd, hz]
    refine Prod.ext ?_ (by simp)
    apply Held2.ext <;> simp [add2]
  refine ⟨hsplit, ?_⟩
  intro h f
  rw [hrun, hsplit]
  constructor
  · intro hne hA
    apply hne
    have ha : h.a1 = 0 ∧ h.a2 = 0 := by
      simp only [recA] at hA
      constructor <;> nlinarith [sq_nonneg h.a1, sq_nonneg h.a2]
    rw [ha.1, ha.2]
    exact hz 0 0 0
  · intro hA
    have ha : h.a1 ≠ 0 ∨ h.a2 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hA
      simp [recA, hc.1, hc.2]
    exact (hrun _).mp (hu _ _ ha)

/-- 1 and 2 for side b. -/
theorem side_b_can_be_gained_exactly_where_the_second_count_is_not_nought {F : Type*} [AddCommGroup F]
    [Module ℝ F] (M : Held2 × F → Held2 × F) (run : Held2 × F → Prop)
    (hadd : ∀ (h h' : Held2) (f f' : F),
      M (add2 h h', f + f') = (add2 (M (h, f)).1 (M (h', f')).1, (M (h, f)).2 + (M (h', f')).2))
    (hrun : ∀ x : Held2 × F, run x ↔ M x ≠ ((⟨0, 0, 0, 0⟩ : Held2), (0 : F)))
    (hu : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → run (⟨0, 0, x, y⟩, 0))
    (hv : ∀ (x y : ℝ) (f : F), (x ≠ 0 ∨ y ≠ 0) → ¬ run (⟨x, y, 0, 0⟩, f)) :
    (∀ (h : Held2) (f : F), M (h, f) = M (⟨0, 0, h.b1, h.b2⟩, 0)) ∧
    (∀ (h : Held2) (f : F), run (h, f) ↔ recB h ≠ 0) := by
  have hnz : ∀ (x y : ℝ) (f : F), (x ≠ 0 ∨ y ≠ 0) → M (⟨x, y, 0, 0⟩, f) = (⟨0, 0, 0, 0⟩, 0) := by
    intro x y f hxy
    by_contra hne
    exact hv x y f hxy ((hrun _).mpr hne)
  have hz : ∀ (x y : ℝ) (f : F), M (⟨x, y, 0, 0⟩, f) = (⟨0, 0, 0, 0⟩, 0) := by
    intro x y f
    by_cases hxy : x ≠ 0 ∨ y ≠ 0
    · exact hnz x y f hxy
    · push Not at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      have e : ((⟨0, 0, 0, 0⟩ : Held2), f) = (add2 ⟨1, 0, 0, 0⟩ ⟨-1, 0, 0, 0⟩, f + 0) := by
        refine Prod.ext ?_ (by simp)
        apply Held2.ext <;> simp [add2]
      rw [e, hadd, hnz 1 0 f (Or.inl one_ne_zero), hnz (-1) 0 0 (Or.inl (by norm_num))]
      refine Prod.ext ?_ (by simp)
      apply Held2.ext <;> simp [add2]
  have hsplit : ∀ (h : Held2) (f : F), M (h, f) = M (⟨0, 0, h.b1, h.b2⟩, 0) := by
    intro h f
    have e : (h, f) = (add2 ⟨h.a1, h.a2, 0, 0⟩ ⟨0, 0, h.b1, h.b2⟩, f + (0 : F)) := by
      refine Prod.ext ?_ (by simp)
      apply Held2.ext <;> simp [add2]
    rw [e, hadd, hz]
    refine Prod.ext ?_ (by simp)
    apply Held2.ext <;> simp [add2]
  refine ⟨hsplit, ?_⟩
  intro h f
  rw [hrun, hsplit]
  constructor
  · intro hne hB
    apply hne
    have hb : h.b1 = 0 ∧ h.b2 = 0 := by
      simp only [recB] at hB
      constructor <;> nlinarith [sq_nonneg h.b1, sq_nonneg h.b2]
    rw [hb.1, hb.2]
    exact hz 0 0 0
  · intro hB
    have hb : h.b1 ≠ 0 ∨ h.b2 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hB
      simp [recB, hc.1, hc.2]
    exact (hrun _).mp (hu _ _ hb)

/-- 3 for side a: with nothing left on the other side and the quarter turn, the count left on side a is one
fixed number times the count of the first component. -/
theorem the_count_a_making_of_side_a_leaves_is_one_number_times_the_first_count {F : Type*} [AddCommGroup F]
    [Module ℝ F] (M : Held2 × F → Held2 × F)
    (hadd : ∀ (h h' : Held2) (f f' : F),
      M (add2 h h', f + f') = (add2 (M (h, f)).1 (M (h', f')).1, (M (h, f)).2 + (M (h', f')).2))
    (hsmul : ∀ (r : ℝ) (h : Held2) (f : F), M (smul2 r h, r • f) = (smul2 r (M (h, f)).1, r • (M (h, f)).2))
    (hsplit : ∀ (h : Held2) (f : F), M (h, f) = M (⟨h.a1, h.a2, 0, 0⟩, 0))
    (hJ : (M (⟨0, 1, 0, 0⟩, 0)).1 = commonTurn 0 1 (M (⟨1, 0, 0, 0⟩, 0)).1)
    (hB : (M (⟨1, 0, 0, 0⟩, 0)).1.b1 = 0 ∧ (M (⟨1, 0, 0, 0⟩, 0)).1.b2 = 0) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ (h : Held2) (f : F),
      recA (M (h, f)).1 = k * recA h ∧ (M (h, f)).1.b1 = 0 ∧ (M (h, f)).1.b2 = 0 := by
  set u := (M (⟨1, 0, 0, 0⟩, 0)).1 with hu
  refine ⟨u.a1 * u.a1 + u.a2 * u.a2, add_nonneg (mul_self_nonneg _) (mul_self_nonneg _), ?_⟩
  intro h f
  have e : ((⟨h.a1, h.a2, 0, 0⟩ : Held2), (0 : F)) =
      (add2 (smul2 h.a1 ⟨1, 0, 0, 0⟩) (smul2 h.a2 ⟨0, 1, 0, 0⟩), h.a1 • (0 : F) + h.a2 • (0 : F)) := by
    refine Prod.ext ?_ (by simp)
    apply Held2.ext <;> simp [add2, smul2]
  rw [hsplit, e, hadd, hsmul, hsmul, hJ, ← hu]
  obtain ⟨hb1, hb2⟩ := hB
  dsimp only
  simp only [recA, add2, smul2, commonTurn, hb1, hb2]
  refine ⟨by ring, by ring, by ring⟩

/-- 3 for side b. -/
theorem the_count_a_making_of_side_b_leaves_is_one_number_times_the_second_count {F : Type*} [AddCommGroup F]
    [Module ℝ F] (M : Held2 × F → Held2 × F)
    (hadd : ∀ (h h' : Held2) (f f' : F),
      M (add2 h h', f + f') = (add2 (M (h, f)).1 (M (h', f')).1, (M (h, f)).2 + (M (h', f')).2))
    (hsmul : ∀ (r : ℝ) (h : Held2) (f : F), M (smul2 r h, r • f) = (smul2 r (M (h, f)).1, r • (M (h, f)).2))
    (hsplit : ∀ (h : Held2) (f : F), M (h, f) = M (⟨0, 0, h.b1, h.b2⟩, 0))
    (hJ : (M (⟨0, 0, 0, 1⟩, 0)).1 = commonTurn 0 1 (M (⟨0, 0, 1, 0⟩, 0)).1)
    (hA : (M (⟨0, 0, 1, 0⟩, 0)).1.a1 = 0 ∧ (M (⟨0, 0, 1, 0⟩, 0)).1.a2 = 0) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ (h : Held2) (f : F),
      recB (M (h, f)).1 = k * recB h ∧ (M (h, f)).1.a1 = 0 ∧ (M (h, f)).1.a2 = 0 := by
  set v := (M (⟨0, 0, 1, 0⟩, 0)).1 with hv
  refine ⟨v.b1 * v.b1 + v.b2 * v.b2, add_nonneg (mul_self_nonneg _) (mul_self_nonneg _), ?_⟩
  intro h f
  have e : ((⟨0, 0, h.b1, h.b2⟩ : Held2), (0 : F)) =
      (add2 (smul2 h.b1 ⟨0, 0, 1, 0⟩) (smul2 h.b2 ⟨0, 0, 0, 1⟩), h.b1 • (0 : F) + h.b2 • (0 : F)) := by
    refine Prod.ext ?_ (by simp)
    apply Held2.ext <;> simp [add2, smul2]
  rw [hsplit, e, hadd, hsmul, hsmul, hJ, ← hv]
  obtain ⟨ha1, ha2⟩ := hA
  dsimp only
  simp only [recB, add2, smul2, commonTurn, ha1, ha2]
  refine ⟨by ring, by ring, by ring⟩

/-- 4. On K3's carrier with B01 read over words: under 14:11, 13:28, the poles as ruled, L, R0, Q and Jm, two
held things are one object exactly when a common turn carries the one's two components to the other's. -/
theorem on_K3s_carrier_the_object_is_the_two_components_up_to_a_common_turn_with_P_and_W_proved
    {F T : Type*} [AddCommGroup F] [Module ℝ F]
    (go : T → Held2 × F → Held2 × F) (make : Bool → Held2 × F → Option (Held2 × F))
    (Ma Mb : Held2 × F → Held2 × F)
    (h1411 : ∀ p q : Held2 × F, plainAfterTurn p.1 = plainAfterTurn q.1 →
      ∀ t : T, plainAfterTurn (go t p).1 = plainAfterTurn (go t q).1)
    (haddA : ∀ (h h' : Held2) (f f' : F),
      Ma (add2 h h', f + f') = (add2 (Ma (h, f)).1 (Ma (h', f')).1, (Ma (h, f)).2 + (Ma (h', f')).2))
    (hsmulA : ∀ (r : ℝ) (h : Held2) (f : F), Ma (smul2 r h, r • f) = (smul2 r (Ma (h, f)).1, r • (Ma (h, f)).2))
    (haddB : ∀ (h h' : Held2) (f f' : F),
      Mb (add2 h h', f + f') = (add2 (Mb (h, f)).1 (Mb (h', f')).1, (Mb (h, f)).2 + (Mb (h', f')).2))
    (hsmulB : ∀ (r : ℝ) (h : Held2) (f : F), Mb (smul2 r h, r • f) = (smul2 r (Mb (h, f)).1, r • (Mb (h, f)).2))
    (hrunA : ∀ x : Held2 × F, (make true x).isSome = true ↔ Ma x ≠ ((⟨0, 0, 0, 0⟩ : Held2), (0 : F)))
    (hrunB : ∀ x : Held2 × F, (make false x).isSome = true ↔ Mb x ≠ ((⟨0, 0, 0, 0⟩ : Held2), (0 : F)))
    (hresA : ∀ x x' : Held2 × F, make true x = some x' → x' = Ma x)
    (hresB : ∀ x x' : Held2 × F, make false x = some x' → x' = Mb x)
    (hpoles : ∀ (x y : ℝ) (f : F), (x ≠ 0 ∨ y ≠ 0) →
      (make true (⟨x, y, 0, 0⟩, 0)).isSome = true ∧ (make false (⟨x, y, 0, 0⟩, f)).isSome = false ∧
      (make false (⟨0, 0, x, y⟩, 0)).isSome = true ∧ (make true (⟨0, 0, x, y⟩, f)).isSome = false)
    (h1328 : ∀ p p' : Held2 × F, (make true p = some p' → (make false p').isSome = false) ∧
      (make false p = some p' → (make true p').isSome = false))
    (hJa : (Ma (⟨0, 1, 0, 0⟩, 0)).1 = commonTurn 0 1 (Ma (⟨1, 0, 0, 0⟩, 0)).1)
    (hJb : (Mb (⟨0, 0, 0, 1⟩, 0)).1 = commonTurn 0 1 (Mb (⟨0, 0, 1, 0⟩, 0)).1)
    (h h' : Held2) (e e' : F) (hA : recA h ≠ 0) :
    (operationalSetoid (fun (z : Held2 × F) (p : List (T ⊕ Bool) × (ℝ × ℝ × (ℝ × ℝ × ℝ))) =>
      (p.1.foldl (fun o st => o.bind (Sum.elim (fun t z => some (go t z)) (fun s z => make s z) st)) (some z)).map
        (fun u => plainAfterTurn u.1 p.2))).r (h, e) (h', e') ↔
      ∃ c s : ℝ, c * c + s * s = 1 ∧ commonTurn c s h = h' := by
  -- P for side a and side b, from the poles as ruled
  obtain ⟨hsplitA, hPA⟩ := side_a_can_be_gained_exactly_where_the_first_count_is_not_nought Ma
    (fun x => (make true x).isSome = true) haddA hrunA (fun x y hxy => (hpoles x y 0 hxy).1)
    (fun x y f hxy => by simp [(hpoles x y f hxy).2.2.2])
  obtain ⟨hsplitB, hPB⟩ := side_b_can_be_gained_exactly_where_the_second_count_is_not_nought Mb
    (fun x => (make false x).isSome = true) haddB hrunB (fun x y hxy => (hpoles x y 0 hxy).2.2.1)
    (fun x y f hxy => by simp [(hpoles x y f hxy).2.1])
  have hpole : ∀ p : Held2 × F, ((make true p).isSome = true ↔ recA p.1 ≠ 0) ∧
      ((make false p).isSome = true ↔ recB p.1 ≠ 0) := fun p => ⟨hPA p.1 p.2, hPB p.1 p.2⟩
  -- nothing is left on the other side of the unit making (13:28 with P)
  have hBa : (Ma (⟨1, 0, 0, 0⟩, 0)).1.b1 = 0 ∧ (Ma (⟨1, 0, 0, 0⟩, 0)).1.b2 = 0 := by
    have hs : (make true ((⟨1, 0, 0, 0⟩ : Held2), (0 : F))).isSome = true := (hpoles 1 0 0 (Or.inl one_ne_zero)).1
    obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp hs
    have hc := (h1328 _ p').1 hp'
    have hp'' := hresA _ _ hp'
    have hB0 : recB p'.1 = 0 := by
      by_contra hne
      have := (hpole p').2.mpr hne
      rw [hc] at this
      exact Bool.false_ne_true this
    rw [← hp'']
    simp only [recB] at hB0
    constructor <;> nlinarith [sq_nonneg p'.1.b1, sq_nonneg p'.1.b2]
  have hAb : (Mb (⟨0, 0, 1, 0⟩, 0)).1.a1 = 0 ∧ (Mb (⟨0, 0, 1, 0⟩, 0)).1.a2 = 0 := by
    have hs : (make false ((⟨0, 0, 1, 0⟩ : Held2), (0 : F))).isSome = true :=
      (hpoles 1 0 0 (Or.inl one_ne_zero)).2.2.1
    obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp hs
    have hc := (h1328 _ p').2 hp'
    have hp'' := hresB _ _ hp'
    have hA0 : recA p'.1 = 0 := by
      by_contra hne
      have := (hpole p').1.mpr hne
      rw [hc] at this
      exact Bool.false_ne_true this
    rw [← hp'']
    simp only [recA] at hA0
    constructor <;> nlinarith [sq_nonneg p'.1.a1, sq_nonneg p'.1.a2]
  -- W for both sides
  obtain ⟨kA, _, hWA⟩ := the_count_a_making_of_side_a_leaves_is_one_number_times_the_first_count Ma haddA hsmulA
    hsplitA hJa hBa
  obtain ⟨kB, _, hWB⟩ := the_count_a_making_of_side_b_leaves_is_one_number_times_the_second_count Mb haddB hsmulB
    hsplitB hJb hAb
  have hW : ∀ p q p' q' : Held2 × F, plainAfterTurn p.1 = plainAfterTurn q.1 →
      (make true p = some p' → make true q = some q' → recA p'.1 = recA q'.1) ∧
      (make false p = some p' → make false q = some q' → recB p'.1 = recB q'.1) := by
    intro p q p' q' hpq
    obtain ⟨eA, eB, _, _⟩ := records_of_plainAfterTurn_eq p.1 q.1 hpq
    constructor
    · intro hp hq
      rw [hresA _ _ hp, hresA _ _ hq, (hWA p.1 p.2).1, (hWA q.1 q.2).1, eA]
    · intro hp hq
      rw [hresB _ _ hp, hresB _ _ hq, (hWB p.1 p.2).1, (hWB q.1 q.2).1, eB]
  exact APFPaper10.CountsNowAreAllTheTests.on_K3s_carrier_with_B01_the_object_is_the_two_components_up_to_a_common_turn
    go make h1411 hpole h1328 hW h h' e e' hA

/-- 5. The hypotheses can all be met: the making that keeps one component and drops the other and the third
part, run where the kept component is not nought, meets L, R0, the poles as ruled, 13:28 and Jm. -/
theorem the_hypotheses_can_all_be_met :
    ∃ (Ma Mb : Held2 × ℝ → Held2 × ℝ) (make : Bool → Held2 × ℝ → Option (Held2 × ℝ)),
      (∀ (h h' : Held2) (f f' : ℝ),
        Ma (add2 h h', f + f') = (add2 (Ma (h, f)).1 (Ma (h', f')).1, (Ma (h, f)).2 + (Ma (h', f')).2)) ∧
      (∀ (r : ℝ) (h : Held2) (f : ℝ), Ma (smul2 r h, r • f) = (smul2 r (Ma (h, f)).1, r • (Ma (h, f)).2)) ∧
      (∀ (h h' : Held2) (f f' : ℝ),
        Mb (add2 h h', f + f') = (add2 (Mb (h, f)).1 (Mb (h', f')).1, (Mb (h, f)).2 + (Mb (h', f')).2)) ∧
      (∀ (r : ℝ) (h : Held2) (f : ℝ), Mb (smul2 r h, r • f) = (smul2 r (Mb (h, f)).1, r • (Mb (h, f)).2)) ∧
      (∀ x : Held2 × ℝ, (make true x).isSome = true ↔ Ma x ≠ ((⟨0, 0, 0, 0⟩ : Held2), (0 : ℝ))) ∧
      (∀ x : Held2 × ℝ, (make false x).isSome = true ↔ Mb x ≠ ((⟨0, 0, 0, 0⟩ : Held2), (0 : ℝ))) ∧
      (∀ x x' : Held2 × ℝ, make true x = some x' → x' = Ma x) ∧
      (∀ x x' : Held2 × ℝ, make false x = some x' → x' = Mb x) ∧
      (∀ (x y : ℝ) (f : ℝ), (x ≠ 0 ∨ y ≠ 0) →
        (make true (⟨x, y, 0, 0⟩, 0)).isSome = true ∧ (make false (⟨x, y, 0, 0⟩, f)).isSome = false ∧
        (make false (⟨0, 0, x, y⟩, 0)).isSome = true ∧ (make true (⟨0, 0, x, y⟩, f)).isSome = false) ∧
      (∀ p p' : Held2 × ℝ, (make true p = some p' → (make false p').isSome = false) ∧
        (make false p = some p' → (make true p').isSome = false)) ∧
      ((Ma (⟨0, 1, 0, 0⟩, 0)).1 = commonTurn 0 1 (Ma (⟨1, 0, 0, 0⟩, 0)).1) ∧
      ((Mb (⟨0, 0, 0, 1⟩, 0)).1 = commonTurn 0 1 (Mb (⟨0, 0, 1, 0⟩, 0)).1) := by
  have hA0 : ∀ x y : ℝ, x * x + y * y = 0 ↔ (x = 0 ∧ y = 0) := by
    intro x y
    constructor
    · intro hxy
      constructor <;> nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    · rintro ⟨rfl, rfl⟩
      ring
  refine ⟨fun x => (⟨x.1.a1, x.1.a2, 0, 0⟩, 0), fun x => (⟨0, 0, x.1.b1, x.1.b2⟩, 0),
    fun s x => if s then (if recA x.1 = 0 then none else some (⟨x.1.a1, x.1.a2, 0, 0⟩, 0))
      else (if recB x.1 = 0 then none else some (⟨0, 0, x.1.b1, x.1.b2⟩, 0)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro h h' f f'
    refine Prod.ext ?_ (by simp)
    apply Held2.ext <;> simp [add2]
  · intro r h f
    refine Prod.ext ?_ (by simp)
    apply Held2.ext <;> simp [smul2]
  · intro h h' f f'
    refine Prod.ext ?_ (by simp)
    apply Held2.ext <;> simp [add2]
  · intro r h f
    refine Prod.ext ?_ (by simp)
    apply Held2.ext <;> simp [smul2]
  · intro x
    by_cases hx : recA x.1 = 0
    · simp only [recA] at hx
      have := (hA0 _ _).mp hx
      simp [recA, this.1, this.2]
    · have hx' : ¬ (x.1.a1 = 0 ∧ x.1.a2 = 0) := fun hc => hx (by simp [recA, hc.1, hc.2])
      simp only [if_true, hx, if_false, Option.isSome_some, ne_eq, true_iff]
      intro hc
      apply hx'
      have e1 := congrArg (fun p : Held2 × ℝ => p.1.a1) hc
      have e2 := congrArg (fun p : Held2 × ℝ => p.1.a2) hc
      exact ⟨e1, e2⟩
  · intro x
    by_cases hx : recB x.1 = 0
    · simp only [recB] at hx
      have := (hA0 _ _).mp hx
      simp [recB, this.1, this.2]
    · have hx' : ¬ (x.1.b1 = 0 ∧ x.1.b2 = 0) := fun hc => hx (by simp [recB, hc.1, hc.2])
      simp only [Bool.false_eq_true, if_false, hx, Option.isSome_some, ne_eq, true_iff]
      intro hc
      apply hx'
      have e1 := congrArg (fun p : Held2 × ℝ => p.1.b1) hc
      have e2 := congrArg (fun p : Held2 × ℝ => p.1.b2) hc
      exact ⟨e1, e2⟩
  · intro x x' hx
    by_cases h0 : recA x.1 = 0
    · simp [h0] at hx
    · simp only [if_true, h0, if_false, Option.some.injEq] at hx
      exact hx.symm
  · intro x x' hx
    by_cases h0 : recB x.1 = 0
    · simp [h0] at hx
    · simp only [Bool.false_eq_true, if_false, h0, Option.some.injEq] at hx
      exact hx.symm
  · intro x y f hxy
    have hne : x * x + y * y ≠ 0 := fun h0 => by
      obtain ⟨hx, hy⟩ := (hA0 x y).mp h0
      rcases hxy with hxy | hxy <;> contradiction
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [recA, recB, hne]
  · intro p p'
    constructor
    · intro hp
      by_cases h0 : recA p.1 = 0
      · simp [h0] at hp
      · simp only [if_true, h0, if_false, Option.some.injEq] at hp
        subst hp
        simp [recB]
    · intro hp
      by_cases h0 : recB p.1 = 0
      · simp [h0] at hp
      · simp only [Bool.false_eq_true, if_false, h0, Option.some.injEq] at hp
        subst hp
        simp [recA]
  · apply Held2.ext <;> simp [commonTurn]
  · apply Held2.ext <;> simp [commonTurn]

end APFPaper10.ThePolesAsRuled

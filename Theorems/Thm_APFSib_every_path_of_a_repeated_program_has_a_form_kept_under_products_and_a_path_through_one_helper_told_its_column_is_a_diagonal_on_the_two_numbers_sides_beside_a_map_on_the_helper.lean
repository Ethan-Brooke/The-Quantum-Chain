/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_every_path_of_a_repeated_program_has_a_form_kept_under_products_and_a_path_through_one_helper_told_its_column_is_a_diagonal_on_the_two_numbers_sides_beside_a_map_on_the_helper
title: Every path of a repeated program has a form kept under products; and a path through one helper, told its
 column, is a diagonal on the two numbers' sides beside a map on the helper
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 11:34 Pacific: "proceed", to this seat's line on item 5, nearness to CZ of the
 register with a carrier. The sum of the losses asks every path, not the good ones alone, to be a map on the held
 beside a map on the helper; this row gives the form. Row 220 (through_one_helper,
 one_meeting_then_a_map_read_out); row 221 (pathMap); row 237 (repM, whose rep_keeps the first theorem follows).
status: PROVED, for all instruments and every rule of meeting. It asks nothing of any world.
statement: in words. u and v are two numbers other than helper 3. A map is "of the form" if it is a diagonal
 map, whose entry at a corner is set by the sides of u and v there, followed after a map on helper 3.
 1. (rep_maps_all) R is a program with paths mR, and Inv a condition every path of R keeps. If one is of a form
    F, every path of R is, and F is kept under products, then every path of R repeated is of the form F.
 2. (helper_past_diag, diag_form_mul, diag_form_one, diag_form_helper) A map on helper 3 passes such a diagonal;
    so the form is kept under products; one is of the form, and so is a map on helper 3.
 3. (a_path_with_both_meetings_told_its_column_is_a_diagonal_beside_the_helper,
    a_path_with_one_meeting_told_its_column_is_a_diagonal_beside_the_helper) Where the reading's branch map is a
    multiple of a column beside a row, a path with both meetings, or with one, after a column beside a row and
    any map on helper 3, is of the form. Nothing is asked of sizes, and the reading may tell.
note: The diagonal need not be of size one, and may be nought. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_program_repeated_until_its_tag_stops_has_the_paths_its_rounds_build_and_where_each_round_stops_with_share_p_the_stopped_paths_keep_all_but_one_less_p_to_the_number_of_rounds
import Theorems.Thm_APFSib_the_round_that_tells_has_the_rounds_paths_with_fuller_tags_and_a_path_told_its_column_is_CZ_or_a_turn_after_the_turns_read_from_what_it_is_told

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry
  APFSib.OneHelper APFSib.TryPaths APFSib.TryPathsThm APFSib.Repeat APFSib.RepeatThm

namespace APFSib.DiagPathThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

variable {S : Type}

/-- **Every path of a repeated program has a form kept under products.** -/
theorem rep_maps_all {T : Type} (stop : T → Bool)
    (mR : (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (Inv : (Fin 4 → S) → Prop)
    (hkeep : ∀ e, Inv e → ∀ x ∈ mR e, Inv x.2.1) (F : Matrix W4 W4 ℂ → Prop) (h1 : F 1)
    (hF : ∀ e, Inv e → ∀ x ∈ mR e, F x.2.2) (hmul : ∀ a b, F a → F b → F (a * b)) :
    ∀ (N : ℕ) (s : Fin 4 → S), Inv s → ∀ y ∈ repM stop mR N s, F y.2.2 := by
  intro N
  induction N with
  | zero =>
    intro s _ y hy
    have hy' : y ∈ ({([], s, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ)) := hy
    rw [Multiset.mem_singleton] at hy'
    rw [hy']
    exact h1
  | succ N ih =>
    intro s hs y hy
    have hy' : y ∈ (mR s).bind fun x =>
        (if stop x.1 = true then ({([x.1], x.2.1, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ))
          else (repM stop mR N x.2.1).bind fun z =>
            ({(x.1 :: z.1, z.2.1, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ)).map
              (after z.2.2)).map (after x.2.2) := hy
    obtain ⟨x, hx, hyx⟩ := Multiset.mem_bind.mp hy'
    obtain ⟨y1, hy1, rfl⟩ := Multiset.mem_map.mp hyx
    show F (y1.2.2 * x.2.2)
    by_cases hst : stop x.1 = true
    · rw [if_pos hst, Multiset.mem_singleton] at hy1
      rw [hy1]
      show F (1 * x.2.2)
      rw [Matrix.one_mul]
      exact hF s hs x hx
    · rw [if_neg hst] at hy1
      obtain ⟨z, hz, hy1z⟩ := Multiset.mem_bind.mp hy1
      obtain ⟨y2, hy2, rfl⟩ := Multiset.mem_map.mp hy1z
      rw [Multiset.mem_singleton] at hy2
      show F ((after z.2.2 y2).2.2 * x.2.2)
      rw [hy2]
      show F (1 * z.2.2 * x.2.2)
      rw [Matrix.one_mul]
      exact hmul _ _ (ih x.2.1 (hkeep s hs x hx) z hz) (hF s hs x hx)

/-! ## The form: a diagonal on the sides of u and v, beside a map on helper 3 -/

/-- A map on helper 3 passes a diagonal set by the sides of two other numbers. -/
theorem helper_past_diag (u v : Fin 4) (hu : u ≠ 3) (hv : v ≠ 3) (d : Fin 2 → Fin 2 → ℂ) (X : M2') :
    onWay4 3 X * (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 v w)) =
      (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 v w)) * onWay4 3 X := by
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, onWay4, Matrix.of_apply]
  by_cases h : ∀ k : Fin 4, k ≠ 3 → side4 k a = side4 k b
  · rw [if_pos h, h u hu, h v hv]
    ring
  · rw [if_neg h]
    ring

/-- The form is kept under products. -/
theorem diag_form_mul (u v : Fin 4) (hu : u ≠ 3) (hv : v ≠ 3) (a b : Matrix W4 W4 ℂ)
    (ha : ∃ (d : Fin 2 → Fin 2 → ℂ) (X : M2'),
      a = (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 v w)) * onWay4 3 X)
    (hb : ∃ (d : Fin 2 → Fin 2 → ℂ) (X : M2'),
      b = (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 v w)) * onWay4 3 X) :
    ∃ (d : Fin 2 → Fin 2 → ℂ) (X : M2'),
      a * b = (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 v w)) * onWay4 3 X := by
  obtain ⟨d, X, rfl⟩ := ha
  obtain ⟨d', X', rfl⟩ := hb
  refine ⟨fun x y => d x y * d' x y, X * X', ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (onWay4 3 X), helper_past_diag u v hu hv d' X, Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, APFSib.LabelTreeThm.onWay4_mul]

theorem diag_form_helper (u v : Fin 4) (X : M2') :
    ∃ (d : Fin 2 → Fin 2 → ℂ) (X' : M2'),
      onWay4 3 X = (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 v w)) * onWay4 3 X' :=
  ⟨fun _ _ => 1, X, by rw [Matrix.diagonal_one, Matrix.one_mul]⟩

theorem diag_form_one (u v : Fin 4) :
    ∃ (d : Fin 2 → Fin 2 → ℂ) (X : M2'),
      (1 : Matrix W4 W4 ℂ) = (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 v w)) * onWay4 3 X :=
  ⟨fun _ _ => 1, 1, by rw [Matrix.diagonal_one, Matrix.one_mul, APFSib.OneTryThm.onWay4_one]⟩

/-! ## Paths through one helper -/

/-- **A path with both meetings, told its column, is a diagonal beside a map on the helper.** -/
theorem a_path_with_both_meetings_told_its_column_is_a_diagonal_beside_the_helper (u v : Fin 4) (hu : u ≠ 3)
    (hv : v ≠ 3) (r1 r2 : Bool) (G R : M2') (κ : ℂ) (y ρ f e : Fin 2 → ℂ) (kw : M2')
    (hR : R = κ • Matrix.vecMulVec y ρ) :
    ∃ (d : Fin 2 → Fin 2 → ℂ) (X : M2'),
      pathMap u v (TryTag.gate r1 r2 G R) * onWay4 3 (Matrix.vecMulVec f e * kw) =
        (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 v w)) * onWay4 3 X := by
  subst hR
  refine ⟨fun x b => ρ (met r2 b) * G (met r2 b) (met r1 x) * f (met r1 x),
    (κ • Matrix.vecMulVec y e) * kw, ?_⟩
  have h1 := APFSib.OneHelperThm.through_one_helper u v hu hv r1 r2 y ρ f (e ᵥ* kw) G
  rw [Matrix.vecMulVec_mul, Matrix.smul_mul, Matrix.vecMulVec_mul]
  simp only [pathMap, APFSib.OneHelperThm.onWay4_smul, Matrix.smul_mul, Matrix.mul_smul]
  rw [h1]

/-- **A path with one meeting, told its column, is a diagonal beside a map on the helper,** whether or not its
reading tells. -/
theorem a_path_with_one_meeting_told_its_column_is_a_diagonal_beside_the_helper (u v : Fin 4) (hu : u ≠ 3)
    (r1 : Bool) (G R : M2') (κ : ℂ) (y ρ f e : Fin 2 → ℂ) (kw : M2')
    (hR : R = κ • Matrix.vecMulVec y ρ) :
    ∃ (d : Fin 2 → Fin 2 → ℂ) (X : M2'),
      pathMap u v (TryTag.undo r1 G R) * onWay4 3 (Matrix.vecMulVec f e * kw) =
        (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 v w)) * onWay4 3 X := by
  subst hR
  refine ⟨fun x _ => (ρ ᵥ* G) (met r1 x) * f (met r1 x), (κ • Matrix.vecMulVec y e) * kw, ?_⟩
  have h1 := APFSib.OneHelperThm.one_meeting_then_a_map_read_out u hu r1 y ρ f (e ᵥ* kw) G
  rw [Matrix.vecMulVec_mul, Matrix.smul_mul, Matrix.vecMulVec_mul]
  simp only [pathMap, APFSib.OneHelperThm.onWay4_smul, Matrix.smul_mul, Matrix.mul_smul]
  rw [h1]

end APFSib.DiagPathThm

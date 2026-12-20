/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_on_one_Gaussian_number_every_turn_that_keeps_the_knock_commutes_two_parts_is_the_least_on_which_the_corner_does_not_and_three_records_hop_by_body_diagonals
title: P9, why two parts. On one Gaussian number every additive map that keeps the knock is a multiplication, so any
 two commute; on a two-part number the corner and a ring's quarter turn do not commute. And three records of the
 one-axis rule move a number only along the eight body diagonals
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 12:15: "seekers going to get it in a min... lets work on the others", after this
 seat's seam survey (P3/P4, P5/P6, P7, P8, P9, P11) and the corner and tie packets of the day.
status: theorems on supplied definitions (APFPaper6.MarkWorld.relay, the corner; APFPaper6.MarkGrid.tickField, one
 record of the one-axis rule on a field; MarkGrid.onlyAt, ahead, behind) and Mathlib. One Gaussian number is a pair
 of whole numbers (r, x) with the knock (r, x) to (-x, r). Research under record 196; no count change.
statement: in words.
 1. On one Gaussian number, an additive map that keeps the knock is multiplication by its value at one.
 2. So any two such maps commute: on one Gaussian number, turns that keep the knock never fail to commute.
 3. On a two-part number, the corner (relay) and a quarter turn of the second ring both keep the knock, and they do
    not commute.
 4. Three records of the one-axis rule, onto the three axes in turn, move a number held at one place only to the
    eight places one step along every axis: the body diagonals.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. That turns about two axes must fail to
 commute on what a way holds is P8's geometry read by hand; "nothing more" in P9 is not derived here.
-/
import Definitions.Def_APFPaper6_MarksOnTheGrid
import Definitions.Def_APFPaper6_TwoWaysAtAPlace

set_option autoImplicit false

namespace APFSib.WhyTwoParts

open APFPaper6.TurnRule3

/-- 1. On one Gaussian number, an additive map that keeps the knock is multiplication by its value at one. -/
theorem on_one_gaussian_number_a_map_that_keeps_the_knock_is_a_multiplication
    (f : ℤ × ℤ →+ ℤ × ℤ) (hf : ∀ u : ℤ × ℤ, f (-u.2, u.1) = (-(f u).2, (f u).1)) (u : ℤ × ℤ) :
    f u = (u.1 * (f (1, 0)).1 - u.2 * (f (1, 0)).2, u.1 * (f (1, 0)).2 + u.2 * (f (1, 0)).1) := by
  have hu : u = u.1 • ((1 : ℤ), (0 : ℤ)) + u.2 • ((0 : ℤ), (1 : ℤ)) := by
    ext <;> simp
  have h01 : f ((0 : ℤ), (1 : ℤ)) = (-(f (1, 0)).2, (f (1, 0)).1) := by
    have := hf ((1 : ℤ), (0 : ℤ))
    simpa using this
  rw [hu, map_add, map_zsmul, map_zsmul, h01]
  ext
  · simp; ring
  · simp

/-- 2. So any two such maps commute. -/
theorem on_one_gaussian_number_two_maps_that_keep_the_knock_commute
    (f g : ℤ × ℤ →+ ℤ × ℤ)
    (hf : ∀ u : ℤ × ℤ, f (-u.2, u.1) = (-(f u).2, (f u).1))
    (hg : ∀ u : ℤ × ℤ, g (-u.2, u.1) = (-(g u).2, (g u).1)) (u : ℤ × ℤ) :
    f (g u) = g (f u) := by
  rw [on_one_gaussian_number_a_map_that_keeps_the_knock_is_a_multiplication f hf (g u),
    on_one_gaussian_number_a_map_that_keeps_the_knock_is_a_multiplication g hg u,
    on_one_gaussian_number_a_map_that_keeps_the_knock_is_a_multiplication g hg (f u),
    on_one_gaussian_number_a_map_that_keeps_the_knock_is_a_multiplication f hf u]
  ext <;> simp <;> ring

/-- 3. On a two-part number the corner and a quarter turn of the second ring keep the knock and do not commute. -/
theorem on_a_two_part_number_the_corner_and_a_rings_quarter_turn_do_not_commute
    (D : Num4 → Num4) (hD : ∀ q : Num4, D q = ⟨q.r, q.x, q.z, -q.y⟩) :
    (∀ q : Num4, D (APFPaper6.TwoWays.quarter q) = APFPaper6.TwoWays.quarter (D q)) ∧
    (∀ q : Num4, APFPaper6.MarkWorld.relay (APFPaper6.TwoWays.quarter q) =
      APFPaper6.TwoWays.quarter (APFPaper6.MarkWorld.relay q)) ∧
    APFPaper6.MarkWorld.relay (D ⟨1, 0, 0, 0⟩) ≠ D (APFPaper6.MarkWorld.relay ⟨1, 0, 0, 0⟩) := by
  refine ⟨fun q => ?_, fun q => ?_, ?_⟩
  · rw [hD, hD]; ext <;> simp [APFPaper6.TwoWays.quarter]
  · simp only [APFPaper6.MarkWorld.relay, APFPaper6.TwoWays.quarter]; ext <;> dsimp only <;> ring
  · rw [hD, hD]; simp [APFPaper6.MarkWorld.relay]

/-- 4. Three records of the one-axis rule move a number held at one place only to the eight body diagonals. -/
theorem three_records_move_a_number_only_along_the_body_diagonals (q : Num4) (p : V3)
    (hp : ¬ ((p.x = 1 ∨ p.x = -1) ∧ (p.y = 1 ∨ p.y = -1) ∧ (p.z = 1 ∨ p.z = -1))) :
    APFPaper6.MarkGrid.tickField 2 (APFPaper6.MarkGrid.tickField 1
      (APFPaper6.MarkGrid.tickField 0 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ q))) p = ⟨0, 0, 0, 0⟩ := by
  have z : ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ q ⟨a, b, c⟩ = ⟨0, 0, 0, 0⟩ := by
    intro a b c h
    simp only [APFPaper6.MarkGrid.onlyAt]
    rw [if_neg]
    intro he
    have ha := congrArg V3.x he
    have hb := congrArg V3.y he
    have hc := congrArg V3.z he
    simp at ha hb hc
    omega
  have hor : (p.x - 1 ≠ 0 ∧ p.x + 1 ≠ 0) ∨ (p.y - 1 ≠ 0 ∧ p.y + 1 ≠ 0) ∨ (p.z - 1 ≠ 0 ∧ p.z + 1 ≠ 0) := by
    omega
  have b0 : ∀ r : V3, APFPaper6.MarkGrid.behind 0 r = ⟨r.x - 1, r.y, r.z⟩ := fun r => rfl
  have b1 : ∀ r : V3, APFPaper6.MarkGrid.behind 1 r = ⟨r.x, r.y - 1, r.z⟩ := fun r => rfl
  have b2 : ∀ r : V3, APFPaper6.MarkGrid.behind 2 r = ⟨r.x, r.y, r.z - 1⟩ := fun r => rfl
  have a0 : ∀ r : V3, APFPaper6.MarkGrid.ahead 0 r = ⟨r.x + 1, r.y, r.z⟩ := fun r => rfl
  have a1 : ∀ r : V3, APFPaper6.MarkGrid.ahead 1 r = ⟨r.x, r.y + 1, r.z⟩ := fun r => rfl
  have a2 : ∀ r : V3, APFPaper6.MarkGrid.ahead 2 r = ⟨r.x, r.y, r.z + 1⟩ := fun r => rfl
  simp only [APFPaper6.MarkGrid.tickField, b0, b1, b2, a0, a1, a2]
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : ∀ b c : ℤ, APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ q ⟨p.x - 1, b, c⟩ = ⟨0, 0, 0, 0⟩ :=
      fun b c => z _ _ _ (Or.inl h1)
    have e2 : ∀ b c : ℤ, APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ q ⟨p.x + 1, b, c⟩ = ⟨0, 0, 0, 0⟩ :=
      fun b c => z _ _ _ (Or.inl h2)
    simp [e1, e2, APFPaper6.MarkWorld.relay]
  · have e1 : ∀ a c : ℤ, APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ q ⟨a, p.y - 1, c⟩ = ⟨0, 0, 0, 0⟩ :=
      fun a c => z _ _ _ (Or.inr (Or.inl h1))
    have e2 : ∀ a c : ℤ, APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ q ⟨a, p.y + 1, c⟩ = ⟨0, 0, 0, 0⟩ :=
      fun a c => z _ _ _ (Or.inr (Or.inl h2))
    simp [e1, e2, APFPaper6.MarkWorld.relay]
  · have e1 : ∀ a b : ℤ, APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ q ⟨a, b, p.z - 1⟩ = ⟨0, 0, 0, 0⟩ :=
      fun a b => z _ _ _ (Or.inr (Or.inr h1))
    have e2 : ∀ a b : ℤ, APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ q ⟨a, b, p.z + 1⟩ = ⟨0, 0, 0, 0⟩ :=
      fun a b => z _ _ _ (Or.inr (Or.inr h2))
    simp [e1, e2, APFPaper6.MarkWorld.relay]

end APFSib.WhyTwoParts

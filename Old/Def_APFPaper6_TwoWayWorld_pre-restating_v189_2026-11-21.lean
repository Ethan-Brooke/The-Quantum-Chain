/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-18; not gated, not reviewed)
name: APFPaper6_TwoWayWorld
title: A supplied order of records with two ways: the grid of one context, its counts, the same grid made finer, its place in the family of all finenesses, and the stretch of the two ways of the family
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-18 23:14 to 23:24 PST (quoted in Def_APFPaper6_OrderCone). The author's rulings
 of 2026-11-18 15:17 and 15:39 HST: a context has finitely many held states, and a continuum comes only
 through a family of finer resolutions, which is more contexts joined by ways between them.
standing: SUPPLIED. Bare data. It meets no declared form and is not derived from the eight. Every part is
 this seat's choice: that there are exactly two ways; that a context is a grid with one least step on each
 way; that a finer context divides each step into equal parts; that the family is the rational pairs.
statement: a record of the grid is a pair of whole numbers, how far along the first way and how far along
 the second, ordered when neither falls. gainA and gainB are the two gains from one record to another. cells
 is their product. routeSteps is their sum. finer k is the same record in the context whose steps are k
 times smaller. place n is where a record of the context of fineness n sits in the family. stretch a b
 multiplies the first way by a and the second by b. cellsQ is the product of the two gains in the family.
 stretchIso a b is the stretch as a symmetry of the order of the family, for positive a and b.
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Hom.Basic

set_option autoImplicit false
namespace APFPaper6.TwoWayWorld

/-- The gain along the first way from `x` to `y`. -/
def gainA (x y : ℕ × ℕ) : ℤ := (y.1 : ℤ) - (x.1 : ℤ)

/-- The gain along the second way from `x` to `y`. -/
def gainB (x y : ℕ × ℕ) : ℤ := (y.2 : ℤ) - (x.2 : ℤ)

/-- The cells between `x` and `y`: one for each pair of a step on the first way and a step on the
second. -/
def cells (x y : ℕ × ℕ) : ℤ := gainA x y * gainB x y

/-- The single steps of any route from `x` to `y`. -/
def routeSteps (x y : ℕ × ℕ) : ℤ := gainA x y + gainB x y

/-- The same record in the context whose steps are `k` times smaller. -/
def finer (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (k * p.1, k * p.2)

/-- Where a record of the context of fineness `n` sits in the family. -/
def place (n : ℕ) (p : ℕ × ℕ) : ℚ × ℚ := ((p.1 : ℚ) / (n : ℚ), (p.2 : ℚ) / (n : ℚ))

/-- Stretching the first way by `a` and the second by `b`. -/
def stretch (a b : ℚ) (p : ℚ × ℚ) : ℚ × ℚ := (a * p.1, b * p.2)

/-- The cells between two records of the family. -/
def cellsQ (x y : ℚ × ℚ) : ℚ := (y.1 - x.1) * (y.2 - x.2)

/-- The stretch as a symmetry of the order of the family. -/
def stretchIso (a b : ℚ) (ha : 0 < a) (hb : 0 < b) : ℚ × ℚ ≃o ℚ × ℚ where
  toFun := stretch a b
  invFun := stretch a⁻¹ b⁻¹
  left_inv := by
    intro p
    show (a⁻¹ * (a * p.1), b⁻¹ * (b * p.2)) = p
    rw [inv_mul_cancel_left₀ ha.ne', inv_mul_cancel_left₀ hb.ne']
  right_inv := by
    intro p
    show (a * (a⁻¹ * p.1), b * (b⁻¹ * p.2)) = p
    rw [mul_inv_cancel_left₀ ha.ne', mul_inv_cancel_left₀ hb.ne']
  map_rel_iff' := by
    intro p q
    show (a * p.1 ≤ a * q.1 ∧ b * p.2 ≤ b * q.2) ↔ (p.1 ≤ q.1 ∧ p.2 ≤ q.2)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_mul_le_mul_left h1 ha, le_of_mul_le_mul_left h2 hb⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2 hb.le⟩

end APFPaper6.TwoWayWorld

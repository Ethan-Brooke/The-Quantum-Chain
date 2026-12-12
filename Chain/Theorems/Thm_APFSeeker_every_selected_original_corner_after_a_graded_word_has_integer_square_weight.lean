/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_every_selected_original_corner_after_a_graded_word_has_integer_square_weight
title: Every selected corner reached by an original word from a graded field has integer-square weight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original two-way flat-grid execution and K4's selected joint corner in Paper 5 Supplement v7.33.
status: Arbitrary executed finite words on the original native fragment alphabet, conditional on the explicit field grade.
statement: Each selected output corner of an executed word lies on one integer axis. Its weight is a square and differs from the tube target 128. The original physical side projections give that same corner weight.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_native_word_preserves_the_integer_axis_of_each_joint_corner
import Theorems.Thm_APFSeeker_the_tube_corner_at_one_hundred_twenty_eight_requires_two_signed_components

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open Seeker.Corner126 (coords score)
open Seeker.Phase126 (Valid band height axis)

namespace Seeker.Weights126

theorem onOneAxis (e : Bool) (J : TwoWays.Joint2) (v : axis e J) (a b : Bool) :
    (coords J a b).1 = 0 ∨ (coords J a b).2 = 0 := by
  cases e <;> obtain ⟨h1,h2,h3,h4⟩ := v <;> cases a <;> cases b <;> simp [coords, *]

theorem allCorners {g h : Ctx} {x : St g} {z : St h} {t : ℤ} (grade : Valid t x.1.2)
    (w : Word Fr g h) (ran : Executes step w x z) (p q : V3) (a b : Bool) :
    (∃ n : ℤ, score (z.1.2 p q) a b = n^2) ∧ score (z.1.2 p q) a b ≠ 128 := by
  obtain ⟨s,inBand⟩ := Phase126.along w ran grade
  exact Corner126.fromAxis _ a b (onOneAxis _ _ (inBand p q) a b)

theorem afterPrefix {g h k : Ctx} {x : St g} {y : St h} {z : St k}
    (w : Word Fr g h) (prefixRun : Executes step w x y) {t : ℤ} (grade : Valid t y.1.2)
    (u : Word Fr h k) (whole : Executes step (w.append u) x z) (p q : V3) (a b : Bool) :
    (∃ n : ℤ, score (z.1.2 p q) a b = n^2) ∧
    TwoWays.jweight (TwoWays.gainSecond b (TwoWays.gainFirst a (z.1.2 p q))) ≠ 128 := by
  obtain ⟨y',first,tail⟩ := (executes_append step _ _ _ _).mp whole
  have eq : y' = y := (Pair083.reached83 w first).symm.trans (Pair083.reached83 w prefixRun)
  subst y'
  rw [Corner126.projected]
  exact allCorners grade u tail p q a b

end Seeker.Weights126

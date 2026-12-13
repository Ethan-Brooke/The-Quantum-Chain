/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_one_integer_winding_with_fixed_steps_cannot_read_two_independent_axes
title: The two translation laws on an integer-valued winding counter have no simultaneous solution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in TurnCounts139; Builder pass 608, section 3.
statement: The two translation laws on an integer-valued winding counter have no simultaneous solution.
-/
import Mathlib.Data.Int.Init
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Seeker.TurnCounts139



private theorem repeated (f : ℤ → ℤ) (a d : ℤ) (h : ∀ n, f (n + a) = f n + d)
    (k n : ℤ) : f (n + k*a) = f n + k*d := by
  induction k using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [show n + (j + 1)*a = (n + j*a) + a by ring, h, ih]
    ring
  | pred j ih =>
    have step := h (n + (-(j:ℤ)-1)*a)
    rw [show n + (-(j:ℤ)-1)*a + a = n+(-(j:ℤ))*a by ring, ih] at step
    linear_combination -step

/-- A fixed increment a per horizontal step and b per vertical step cannot give
    the ordinary two-axis count laws, even if both readings of winding are arbitrary. -/
theorem oneWindingCannotGiveTwoAxes (p : ℤ → ℤ × ℤ) (a b : ℤ)
    (east : ∀ n, p (n+a) = ((p n).1 + 1, (p n).2))
    (north : ∀ n, p (n+b) = ((p n).1, (p n).2 + 1)) : False := by
  have he (n : ℤ) : (p (n+a)).1 = (p n).1 + 1 := congrArg Prod.fst (east n)
  have hn (n : ℤ) : (p (n+b)).1 = (p n).1 + 0 := by simpa using congrArg Prod.fst (north n)
  have e := repeated (fun n => (p n).1) a 1 he b 0
  have f := repeated (fun n => (p n).1) b 0 hn a 0
  simp only [zero_add, mul_zero, add_zero, mul_one] at e f
  rw [mul_comm b a, f] at e
  have hb : b = 0 := by omega
  have y := congrArg Prod.snd (north 0)
  change (p (0+b)).2 = (p 0).2 + 1 at y
  rw [hb, add_zero] at y
  omega

end Seeker.TurnCounts139

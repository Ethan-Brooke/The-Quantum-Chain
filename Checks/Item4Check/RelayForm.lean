import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
open Complex

namespace APFSib.RelayForm

/-- A quarter turn to the power `e`, as a complex number: 1, i, −1, −i. -/
def qt (e : Fin 4) : ℂ := I ^ (e : ℕ)

theorem qt_vals : qt 0 = 1 ∧ qt 1 = I ∧ qt 2 = -1 ∧ qt 3 = -I := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [qt, pow_succ]

/-- **Two columns of quarter turns are orthogonal exactly when their second turns are opposite relative to their
first.** For a two-by-two carrying whose four entries are quarter turns, the two input parts go to orthogonal outputs
(so every number's weight is doubled, as the relay does) exactly when `d − c = b − a + 2`. So the carrying is the
relay `(U + iV, U − iV)` up to a quarter turn on each output part and one on the second input part; the turn left
free on that input part is `b − a`, and the relay's own is `+1` where its mirror's is `−1`: the hand. -/
theorem quarter_turn_columns_orthogonal_iff (a b c d : Fin 4) :
    (starRingEnd ℂ (qt a) * qt b + starRingEnd ℂ (qt c) * qt d = 0) ↔
      ((d : ZMod 4) - c = b - a + 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := qt_vals
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3] <;>
    simp [Complex.ext_iff] <;> decide

/-- The relay's entries: `U ↦ (1, 1)`, `V ↦ (i, −i)`, i.e. exponents `a = 0, b = 1, c = 0, d = 3`. They meet the
condition, and so does the mirror `b = 3, d = 1`. -/
theorem the_relay_and_its_mirror_meet_it :
    ((3 : ZMod 4) - 0 = 1 - 0 + 2) ∧ ((1 : ZMod 4) - 0 = 3 - 0 + 2) := by decide

end APFSib.RelayForm

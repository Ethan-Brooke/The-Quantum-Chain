/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_parity_statements_for_signed_receiver_tests
title: Parity in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Parity161.lean and its original source and build records.
statement: Eleven native ticks from the second capture, retaining pass 143's literal displacement (+1,+2,-2), cannot put a packet there. This follows from the number of Y ticks alone, for every supplied link table and every initial field.
-/
import Definitions.Def_APFSeeker_TheParityForSignedReceiverTests

set_option autoImplicit false

namespace Seeker.Parity161

open APFOne APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWaysGrid APFSib.Links

open Seeker.Impulse161 (runField)

open Seeker.Native142 (combine zeroCombine)

private theorem selectRow (p : V3) (f : JField) : inRow p.y (madeFirstF p false f) := by
  intro a q off
  have h : a ≠ p := by rintro rfl; exact off rfl
  simp [madeFirstF,h]

private theorem afterTick (k : Fin 3) (L : LinksQ) (j : ℤ) (f : JField) (h : inRow j f) :
    inRow (if k=1 then j+1 else j) (tickFirstThrough k (L k) f) := by
  intro p q off
  change combine _ _ (f (behind k p) q) (f (ahead k p) q) = zeroJ
  have left : f (behind k p) q = zeroJ := by
    apply h
    fin_cases k <;> simp [behind] at * <;> omega
  have right : f (ahead k p) q = zeroJ := by
    apply h
    fin_cases k <;> simp [ahead] at * <;> omega
  rw [left,right,zeroCombine]

private theorem flight (L : LinksQ) (ks : List (Fin 3)) (j : ℤ) (f : JField) (h : inRow j f) :
    inRow (lastRow ks j) (runField L ks f) := by
  induction ks generalizing j f with
  | nil => exact h
  | cons k ks ih => exact ih _ _ (afterTick k L j f h)

/-- Eleven native ticks from the second capture, retaining pass 143's literal
displacement (+1,+2,-2), cannot put a packet there. This follows from the
number of Y ticks alone, for every supplied link table and every initial field. -/
theorem literalDark (s : StQ (Trial142.context 19)) (q : V3) :
    (Trial142.reached 9 (Word160.terminal .across s)).1.1.2 ⟨5,-3,-6⟩ q = zeroJ := by
  rw [Clock161.continued s 9]
  apply flight _ _ _ _ (selectRow _ _)
  decide

theorem literalClosed (s : StQ (Trial142.context 19)) (side : Bool) :
    ¬ openFirstAt ⟨5,-3,-6⟩ side (Trial142.reached 9 (Word160.terminal .across s)).1.1.2 := by
  rintro ⟨q,h⟩
  rw [literalDark] at h
  cases side <;> exact h rfl

end Seeker.Parity161

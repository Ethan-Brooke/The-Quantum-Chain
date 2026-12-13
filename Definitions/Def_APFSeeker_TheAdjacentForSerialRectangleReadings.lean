/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_TheAdjacentForSerialRectangleReadings
title: Adjacent in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, Adjacent160.lean and its original source and build records.
statement: Defines adjacent data for serial rectangle readings, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_translate_statements_for_serial_rectangle_readings

set_option autoImplicit false

namespace Seeker.Adjacent160

open APFOne.Quarter APFSib.Links APFPaper6.TurnRule3 APFPaper6.MarkGrid

open APFPaper6.TwoWaysGrid Seeker.Patterns139

open Seeker.Translate160 (fiveAt)

/-- Position of the second stencil relative to the original 148 stencil. -/
def loc (p : V3) : V3 := ⟨p.x+2,p.y-4,p.z-2⟩

def pull (f : JField) : JField := fun p q => f (loc p) q

/-- Rebase the discrete primitive at the first column the detector uses. -/
def chart (A : ℤ → ℤ → ZMod 4) (x y : ℤ) : ZMod 4 :=
  if x = 0 then primitive (fun i => A i (y-4)) 3 else A (x+2) (y-4)

def agree (f g : JField) (P : ℤ → Prop) : Prop :=
  ∀ p q, P p.x → f p q = g (loc p) q

end Seeker.Adjacent160

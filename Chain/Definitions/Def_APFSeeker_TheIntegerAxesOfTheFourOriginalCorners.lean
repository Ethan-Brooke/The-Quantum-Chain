/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheIntegerAxesOfTheFourOriginalCorners
title: The integer real or imaginary axis selected at a pair of original grid places
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 on local joint readings and the actual two-way flat integer relay.
status: A property of each component of the original receiver's field.
statement: A single integer offset assigns opposite real and imaginary axes to diagonal and opposed corners at each pair of places.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TheMarkOfThePair

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

namespace Seeker.Phase126

def height (p : V3) : ℤ := p.x + p.y + p.z

def band (d : ℤ) : Bool := decide (d % 4 < 2)

def axis : Bool → TwoWays.Joint2 → Prop
  | true, J => J.1.x = 0 ∧ J.1.y = 0 ∧ J.2.r = 0 ∧ J.2.z = 0
  | false, J => J.1.r = 0 ∧ J.1.z = 0 ∧ J.2.x = 0 ∧ J.2.y = 0

def Valid (t : ℤ) (F : JField) : Prop :=
  ∀ p q, axis (band (t - height p - height q)) (F p q)

def gather (a b : Num4) : Num4 :=
  ⟨(MarkWorld.relay a).r,(MarkWorld.relay a).x,(MarkWorld.relay b).y,(MarkWorld.relay b).z⟩

end Seeker.Phase126

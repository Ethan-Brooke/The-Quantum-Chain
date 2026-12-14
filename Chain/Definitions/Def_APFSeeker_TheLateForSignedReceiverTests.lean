/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_TheLateForSignedReceiverTests
title: Late in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Late161.lean and its original source and build records.
statement: Three independent turns on the occupied sites of the uniform background.
-/
import Theorems.Thm_APFSeeker_the_patch_statements_for_signed_receiver_tests

set_option autoImplicit false

namespace Seeker.Late161

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid Seeker.Impulse161 Seeker.Response161

/-- Three independent turns on the occupied sites of the uniform background. -/
def pattern (first middle target : Bool) (x y : ℤ) : ZMod 4 :=
  if x = 2 ∧ y = 0 then Patch161.sign first else Patch161.pattern middle target x y

def link (first middle target : Bool) := Patterns139.links (pattern first middle target)

def axes : List (Fin 3) := Basis161.axes ++ [2]

def dst : Bool → V3
  | false => ⟨6,-3,-7⟩
  | true => ⟨6,-3,-3⟩

def lower (first middle target offer : Bool) : ℤ × ℤ :=
  let a := response (Word160.detector .across) (link first middle target) axes (dst offer)
  (a.y,a.z)

end Seeker.Late161

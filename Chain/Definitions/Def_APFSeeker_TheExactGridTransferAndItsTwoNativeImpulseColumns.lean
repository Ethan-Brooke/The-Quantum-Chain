/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheExactGridTransferAndItsTwoNativeImpulseColumns
title: The exact complex grid transfer and its two original impulse columns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, the original relay and the original flight reflection.
status: On the supplied original grid and its native impulse response.
statement: The two exact complex columns carry the original native relay through its three ordered axes.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheNativeReflectionAndFiniteFieldSymbolOfTheOriginalFlight
import Mathlib.Data.Complex.Basic


set_option autoImplicit false
noncomputable section
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld
open APFOne.TicksBeforePair (site)
open Seeker.FlightSymbol (Place Slice axis xyz advance impulse gain exchange)

namespace Seeker.Grid118

abbrev R := AddMonoidAlgebra ℂ Place
abbrev Mat := Matrix (Fin 2) (Fin 2) R

def upper (u : Num4) : ℂ := (u.r : ℂ) + (u.x : ℂ) * Complex.I
def lower (u : Num4) : ℂ := (u.y : ℂ) + (u.z : ℂ) * Complex.I

def tick (k : Fin 3) : Mat :=
  !![AddMonoidAlgebra.single (axis k) 1, AddMonoidAlgebra.single (axis k) Complex.I;
     AddMonoidAlgebra.single (-axis k) 1, AddMonoidAlgebra.single (-axis k) (-Complex.I)]

def lap : Mat := tick 0 * (tick 2 * tick 1)

def represents (M : Mat) (s : Fin 2 → Slice) : Prop := ∀ c p,
  (M 0 c).coeff (xyz p) = upper (s c p) ∧ (M 1 c).coeff (xyz p) = lower (s c p)

end Seeker.Grid118
end

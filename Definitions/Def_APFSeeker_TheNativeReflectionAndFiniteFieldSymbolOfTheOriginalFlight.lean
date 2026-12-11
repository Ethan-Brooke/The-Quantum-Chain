/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_TheNativeReflectionAndFiniteFieldSymbolOfTheOriginalFlight
title: Reflection at the home site and the finite-field readout of the original flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original whole-word admission, original grid fragments, Sib 325 item 3.
status: On the stated original grid domain and resource account.
statement: A reflected single native field carries the site-dependent quarter turn. The Laurent matrix reduces both native integer transfers modulo five.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoOpposedHomeComponentsOnAnOriginalGrid
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld
open APFPaper6.TwoWays (cmul)
open APFOne.TicksBeforePair (site)

namespace Seeker.FlightSymbol

/-- One transverse grid slice, including both complex directions at each site. -/
abbrev Slice := V3 → Num4

/-- Lower and upper impulse columns at the original home. -/
def impulse (lower : Bool) : Slice :=
  onlyAt site (if lower then ⟨0,0,1,0⟩ else ⟨1,0,0,0⟩)

/-- The aligned native flight on one transverse slice. -/
def advance (f : Slice) : Slice := tickField 0 (tickField 2 (tickField 1 f))

/-- Exchange the two complex entries at the point. -/
def exchange (u : Num4) : Num4 := ⟨u.y,u.z,u.r,u.x⟩

/-- Central spatial inversion on the original grid. -/
def opposite (p : V3) : V3 := ⟨-p.x,-p.y,-p.z⟩

/-- Common phase at this point in the reflection law. -/
def angle (p : V3) : ZMod 4 := (p.x+p.y+p.z : ℤ)

/-- Scalar giving the indicated fourth root of unity. -/
def phase (k : ZMod 4) : ℤ × ℤ :=
  if k=0 then (1,0) else if k=1 then (0,1) else if k=2 then (-1,0) else (0,-1)

/-- Reflected slice on the same underlying native room. -/
def reflected (f : Slice) (p : V3) : Num4 :=
  cmul (phase (angle p)).1 (phase (angle p)).2 (exchange (f (opposite p)))

/-- The Gaussian-integer gain of the upper impulse after aligned flights. -/
def gain (n : ℕ) : ℤ × ℤ :=
  let t := (advance^[n]) (impulse false) site
  (t.r,t.x)

/-- Native grid coordinates used as exponents of Laurent monomials. -/
abbrev Place := ℤ × ℤ × ℤ

/-- Coefficient ring in which the imaginary unit is represented by two. -/
abbrev K := ZMod 5

/-- Finite spatial stencil over the coefficient ring. -/
abbrev Laurent := AddMonoidAlgebra K Place

/-- A two-column native transfer represented by finite stencils. -/
abbrev Transfer := Matrix (Fin 2) (Fin 2) Laurent

/-- The spatial exponent of a native site. -/
def xyz (p : V3) : Place := (p.x,p.y,p.z)

/-- One positive lattice displacement along the specified axis. -/
def axis (k : Fin 3) : Place := ![(1,0,0),(0,1,0),(0,0,1)] k

/-- Residue of the upper Gaussian entry. -/
def hi (u : Num4) : K := u.r + 2*(u.x:K)

/-- Residue of the lower Gaussian entry. -/
def lo (u : Num4) : K := u.y + 2*(u.z:K)

noncomputable section

/-- One signed shift of a residue. -/
def term (p : Place) (a : K) : Laurent := AddMonoidAlgebra.single p a

/-- The actual two component transfers in one tick. -/
def tickMatrix (k : Fin 3) : Transfer :=
  !![term (axis k) 1,term (axis k) 2;term (-axis k) 1,term (-axis k) (-2)]

/-- The product uses the native order of the three directions. -/
def lapMatrix : Transfer := tickMatrix 0 * (tickMatrix 2 * tickMatrix 1)

/-- Coefficientwise agreement of both matrix columns with the two full native slices. -/
def represents (M : Transfer) (s : Fin 2 → Slice) : Prop := ∀ c p,
  (M 0 c).coeff (xyz p) = hi (s c p) ∧ (M 1 c).coeff (xyz p) = lo (s c p)

end
end Seeker.FlightSymbol

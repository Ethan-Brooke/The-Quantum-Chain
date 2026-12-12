/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheTwoNativeFlightsBeforeTheFirstHomeWrite
title: The two original native flights before the first home write
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original raw pair preparation, native grid ticks and Paper 5 Supplement v7.33.
status: Field data on the two named raw preparations in the original world.
statement: A field retains both native slice histories and a common real or imaginary multiplier.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_full_second_way_returns_at_home_by_one_scalar_without_leakage_to_the_other_heading

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWaysGrid
open APFOne APFOne.CornerScalar
open APFOne.TicksBeforePair (site)
open Seeker.FlightSymbol (Slice advance)

namespace Seeker.Pre128

def Pure (c : ℤ × ℤ) : Prop := c.1 = 0 ∨ c.2 = 0

def left (b : Bool) : Num4 := if b then ⟨1,0,1,0⟩ else ⟨1,0,-1,0⟩

def right (b : Bool) : Num4 := if b then ⟨-1,0,1,0⟩ else ⟨1,0,1,0⟩

def staged (i : Fin 3) (n : ℕ) (u : Num4) : Slice :=
  let f := advance^[n] (onlyAt site u)
  if i = 0 then f else if i = 1 then tickField 1 f else tickField 2 (tickField 1 f)

def Shape (b : Bool) (i j : Fin 3) (F : JField) : Prop :=
  ∃ n m c, Pure c ∧ F = field c (pairF (staged i n (left b)) (staged j m (right b)))

def gaussianProduct (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1)

def superpose (u : Num4) (f g : Slice) : Slice :=
  fun p => nadd (num (u.r,u.x) (f p)) (num (u.y,u.z) (g p))

end Seeker.Pre128

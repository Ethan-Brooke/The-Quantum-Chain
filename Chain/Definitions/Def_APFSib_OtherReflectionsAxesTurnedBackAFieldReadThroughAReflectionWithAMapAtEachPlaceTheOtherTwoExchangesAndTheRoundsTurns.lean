/-
APF Foundation Ledger — definition node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_OtherReflectionsAxesTurnedBackAFieldReadThroughAReflectionWithAMapAtEachPlaceTheOtherTwoExchangesAndTheRoundsTurns
title: Other reflections: axes turned back, a field read through a reflection with a map at each place, the other
 two exchanges of axes, and the turns of the round
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 15:05 Pacific: "Yes - also see if this helps close any gaps elsewhere", to type
 that reflections of the other kind (turning one axis back) also fail for a nudge.
status: SUPPLIED definitions; no claim.
statement: in words.
 1. reflect flip p: the place p with each axis that flip marks turned back (its coordinate taken to its negative).
 2. throughReflection flip s psi: the field read at the reflected place, then the map s p at each place p.
 3. twoAt a b u w: the field with u at the place a, w at the place b, nought elsewhere.
 4. swapV02, swapAxis02, swapL02: the first and third axes exchanged, of places, axes and links.
    swapV12, swapAxis12, swapL12: the second and third axes exchanged.
 5. KeptBySwap02 L g, KeptBySwap12 L g: as KeptByTheSwap, for the other two exchanges.
 6. roundTurns: the three turns of the grid's round, 0 1 2, 1 2 0 and 2 0 1.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheReversalRecipeWithAnyFrameAndLinksKeptByTheExchangeOfTwoAxesUpToATurnAtEachPlace

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

/-- 1. The place with each marked axis turned back. -/
def reflect (flip : Fin 3 → Bool) (p : V3) : V3 :=
  ⟨if flip 0 then -p.x else p.x, if flip 1 then -p.y else p.y, if flip 2 then -p.z else p.z⟩

/-- 2. A field read at the reflected place, then mapped at each place. -/
def throughReflection (flip : Fin 3 → Bool) (s : V3 → Num4 → Num4) (ψ : V3 → Num4) : V3 → Num4 :=
  fun p => s p (ψ (reflect flip p))

/-- 3. `u` at `a`, `w` at `b`, nought elsewhere. -/
def twoAt (a b : V3) (u w : Num4) (q : V3) : Num4 :=
  if q.x = a.x ∧ q.y = a.y ∧ q.z = a.z then u
  else if q.x = b.x ∧ q.y = b.y ∧ q.z = b.z then w else ⟨0, 0, 0, 0⟩

/-- 4. The first and third axes exchanged. -/
def swapV02 (p : V3) : V3 := ⟨p.z, p.y, p.x⟩

def swapAxis02 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | _ => 0

def swapL02 (L : Fin 3 → V3 → ZMod 4) : Fin 3 → V3 → ZMod 4 := fun k p => L (swapAxis02 k) (swapV02 p)

/-- 4. The second and third axes exchanged. -/
def swapV12 (p : V3) : V3 := ⟨p.x, p.z, p.y⟩

def swapAxis12 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | _ => 1

def swapL12 (L : Fin 3 → V3 → ZMod 4) : Fin 3 → V3 → ZMod 4 := fun k p => L (swapAxis12 k) (swapV12 p)

/-- 5. Links kept by the other two exchanges, up to the turn `g` at each place. -/
def KeptBySwap02 (L : Fin 3 → V3 → ZMod 4) (g : V3 → ZMod 4) : Prop :=
  ∀ k p, swapL02 L k p = turnLinks k g (APFOne.TheHandOfAPlace.negL L k) p

def KeptBySwap12 (L : Fin 3 → V3 → ZMod 4) (g : V3 → ZMod 4) : Prop :=
  ∀ k p, swapL12 L k p = turnLinks k g (APFOne.TheHandOfAPlace.negL L k) p

/-- 6. The three turns of the grid's round. -/
def roundTurns : List (List (Fin 3)) := [[0, 1, 2], [1, 2, 0], [2, 0, 1]]

end APFSib.Undoing

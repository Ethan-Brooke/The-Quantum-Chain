/-
name: APFAuditor_ALawOfPairsThatAddsInEachSlotAndAgreesOnSettledRings
title: A law of pairs that adds in each slot and agrees on settled rings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 259 and 260, Closet branch auditor/260-b91513ac, 21 December 2026; private research, carried under
 record 196. Definitions are placed apart from theorems and imports pointed at the rows. No statement is changed.
status: definitions only.
statement: in words.
 1. axis, vary: a number on one ring alone; a context changed at one ring.
 2. Law: one number for each pair of rings, adding in each slot. extend: the product law.
 3. Fits: agreement with the reading of record 243 on single contexts of held rings.
note: Adding in each slot is a condition here. It is not a law of physical superposition.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_WhatTheOneHoldsCarriedAcrossTheOthersOwnHeldRing

set_option autoImplicit false

namespace Auditor260

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259

variable {n m : ℕ}

def axis (k : Fin n) (z : G) : Fin n → G := fun j => if j = k then z else 0

def vary (k : Fin n) (r : St) : CtxN n := fun j => if j = k then r else base

abbrev Law (n m : ℕ) := Fin n → Fin m → (Fin n → G) →+ (Fin m → G) →+ G

def coord (k : Fin n) : (Fin n → G) →+ G :=
  AddMonoidHom.mk' (fun u => u k) (by intros; rfl)

def extend : Law n m := fun k j =>
  ((AddMonoidHom.mul : G →+ G →+ G).comp (coord k)).compl₂ (coord j)

/-- Only the one-context families of actual settled drives and registers
    are used to specify the extension. -/
def Fits (f : Law n m) := ∀ (c : CtxN n) (d : CtxN m), (∀ k, held (c k)) →
    (∀ j, held (d j)) → ∀ k j, f k j (reading [c]) (reading [d]) = answer [c] [d] k j

end Auditor260

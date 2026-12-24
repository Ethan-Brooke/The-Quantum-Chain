/-
name: APFSib_WhatTwoHeldRingsHoldTogetherAskedFiveThingsTheProductAndTheTwoAgreements
title: What two held rings hold together, asked five things, the product and the two agreements
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the joint reviewed, Closet 793e464bb, 22 December 2026, on the author's word to him of 20:36, "Let's review all the recent work by seo and void on the joint"; research, carried
 under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Knocks: how many knocks each of two rings has had. HeldTogether: five conditions on a reading of them, blind, stays, twice, knock and half. product, agreements, corners: the two that meet them.
 joint, turnFirst, turnSecond: the raw joint of two rings, and a knock of either on any joint. The rest are the controls.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace APFSib.WaysToHoldTogether

/-- how many knocks each of the two has had, counted round -/
abbrev Knocks := ZMod 4 × ZMod 4

/-- What two held rings hold together, as a reading `R` of the knocks each has had. -/
structure HeldTogether {Y : Type*} (R : Knocks → Y) (T : Y → Y) : Prop where
  /-- it does not tell which is which -/
  blind : ∀ a b, R (b, a) = R (a, b)
  /-- its own step ends on something the two can hold -/
  stays : ∀ a b, ∃ c d, T (R (a, b)) = R (c, d)
  /-- two of its own steps are the half turn of a member -/
  twice : ∀ a b, T (T (R (a, b))) = R (a + 2, b)
  /-- a knock of one member shows -/
  knock : ∀ a b, R (a + 1, b) ≠ R (a, b)
  /-- a half turn of one member shows -/
  half : ∀ a b, R (a + 2, b) ≠ R (a, b)

/-- The product: the two counts added. -/
def product (s : Knocks) : ZMod 4 := s.1 + s.2

/-- the first and the second output of a ring after `a` knocks, from both marked -/
def outputs (a : ZMod 4) : Bool × Bool := ![(true, true), (false, true), (false, false), (true, false)] a

/-- The two agreements: do the first outputs agree, and do the second outputs agree. -/
def agreements (s : Knocks) : Bool × Bool :=
  ((outputs s.1).1 == (outputs s.2).1, (outputs s.1).2 == (outputs s.2).2)

/-- a held ring's two signs after `a` knocks -/
def mark (a : ZMod 4) : Fin 2 → ℤ := ![![1,1], ![-1,1], ![-1,-1], ![1,-1]] a

/-- the raw joint of two held rings: every sign of the one with every sign of the other -/
def joint (s : Knocks) : Fin 2 → Fin 2 → ℤ := fun i j => mark s.1 i * mark s.2 j

/-- one knock of the first member, and of the second, on any joint -/
def turnFirst (A : Fin 2 → Fin 2 → ℤ) : Fin 2 → Fin 2 → ℤ := ![fun j => - A 1 j, fun j => A 0 j]

def turnSecond (A : Fin 2 → Fin 2 → ℤ) : Fin 2 → Fin 2 → ℤ := fun i => ![- A i 1, A i 0]

/-- The other way, on any joint: the two entries where first meets first and second meets second. It
adds, and exchange leaves it alone on every joint. -/
def corners : (Fin 2 → Fin 2 → ℤ) →+ ℤ × ℤ where
  toFun A := (A 0 0, A 1 1)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Without `blind`: which ring is turned oddly may be kept beside the product. -/
def withTheSecond (s : Knocks) : ZMod 4 × Bool := (s.1 + s.2, decide (s.2.val % 2 = 1))

/-- Without `stays`: the step may stop half way at something no two rings hold (Void's midpoint). -/
def full (s : Knocks) : ZMod 4 × Bool := (s.1 + s.2, decide (s.1.val % 2 = 1) && decide (s.2.val % 2 = 1))

def halfWay (z : (ZMod 4 × Bool) × Bool) : (ZMod 4 × Bool) × Bool :=
  if z.2 then ((z.1.1 + 2, z.1.2), false) else (z.1, true)

/-- Without `knock`: a reading that misses one knock from the start. -/
def missesAKnock (s : Knocks) : ZMod 4 :=
  if s.1 + s.2 = 1 then 0 else if s.1 + s.2 = 3 then 2 else if s.1.val % 2 = 1 then s.1 + s.2 + 1 else s.1 + s.2

/-- Without `half`: a reading that goes dark when the two are a quarter apart. -/
def goesDark (s : Knocks) : Option (ZMod 4) :=
  if s.1.val % 2 = s.2.val % 2 then some (if s.1.val % 2 = 1 then s.1 + s.2 + 1 else s.1 + s.2) else none

end APFSib.WaysToHoldTogether

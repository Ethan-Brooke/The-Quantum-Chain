/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_AWaysNumberWithPartsInAnyRing
title: A way's number with four parts in any commutative ring, the real numbers among them, with the product, the axis units, the side map, a record and a run of records as the typed rule has them, and the number with whole parts read into it
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-21 09:04 HST: "box up - yes, proceed", to this seat's question "Shall I close the
 first gap next, by typing a way's number with real parts and proving the wave theorems over it?".
 Def_APFPaper6_TurnRule3 (pass 61), Def_APFPaper6_TheRuleInWholeNumbersOnAList and
 Def_APFPaper6_TheModelLaidOnTheHeadings (pass 139), whose definitions these copy with the parts in a
 commutative ring in place of the whole numbers.
standing: SUPPLIED. Bare data and the checks a ring asks for. It meets no declared form. Nothing is chosen
 anew: every definition is pass 61's or pass 139's with the kind of part changed. The places stay whole.
 That a way's number has four parts multiplied so is this seat's choice of pass 61, NOT RULED.
statement: NumK K is a number with four parts in K. qmulK is the product, plusK and minusK the sum and the
 difference part by part. unitK is the unit of an axis. sideK a q is the unit of the axis, times q, times
 minus the unit of the first part. recordK a Q x is one record along the axis a, doubled as in pass 139.
 runK runs the records of a list. ofWhole reads a number with whole parts as one with parts in K. The
 instances make NumK K a ring with those operations.
-/
import Definitions.Def_APFPaper6_TheModelLaidOnTheHeadings
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

open APFPaper6.TurnRule3

/-- A way's number with four parts in `K`. -/
@[ext] structure NumK (K : Type*) where
  r : K
  x : K
  y : K
  z : K

variable {K : Type*} [CommRing K]

/-- The product, as pass 61 has it. -/
def qmulK (p q : NumK K) : NumK K :=
  ⟨p.r * q.r - p.x * q.x - p.y * q.y - p.z * q.z,
    p.r * q.x + p.x * q.r + p.y * q.z - p.z * q.y,
    p.r * q.y - p.x * q.z + p.y * q.r + p.z * q.x,
    p.r * q.z + p.x * q.y - p.y * q.x + p.z * q.r⟩

/-- The sum, part by part. -/
def plusK (p q : NumK K) : NumK K := ⟨p.r + q.r, p.x + q.x, p.y + q.y, p.z + q.z⟩

/-- The difference, part by part. -/
def minusK (p q : NumK K) : NumK K := ⟨p.r - q.r, p.x - q.x, p.y - q.y, p.z - q.z⟩

/-- The unit of an axis: nought the first, one the second, anything else the third. -/
def unitK : ℕ → NumK K
  | 0 => ⟨0, 1, 0, 0⟩
  | 1 => ⟨0, 0, 1, 0⟩
  | _ => ⟨0, 0, 0, 1⟩

/-- The unit of the axis, times the number, times minus the unit of the first part. -/
def sideK (a : ℕ) (q : NumK K) : NumK K := qmulK (unitK a) (qmulK q ⟨0, -1, 0, 0⟩)

/-- One record along the axis `a`, on a number at every place; doubled, as in pass 139. -/
def recordK (a : ℕ) (Q : V3 → NumK K) (x : V3) : NumK K :=
  plusK (plusK (Q (hopBack a x)) (sideK a (Q (hopBack a x))))
    (minusK (Q (hopOn a x)) (sideK a (Q (hopOn a x))))

/-- The records along the axes of a list, the first first. -/
def runK : List ℕ → (V3 → NumK K) → V3 → NumK K
  | [], Q => Q
  | a :: rest, Q => runK rest (recordK a Q)

/-- A number with whole parts read as one with parts in `K`. -/
def ofWhole (q : Num4) : NumK K := ⟨(q.r : K), (q.x : K), (q.y : K), (q.z : K)⟩

instance : Zero (NumK K) := ⟨⟨0, 0, 0, 0⟩⟩

instance : One (NumK K) := ⟨⟨1, 0, 0, 0⟩⟩

instance : Add (NumK K) := ⟨plusK⟩

instance : Mul (NumK K) := ⟨qmulK⟩

instance : Neg (NumK K) := ⟨fun q => ⟨-q.r, -q.x, -q.y, -q.z⟩⟩

/-- A number with parts in `K` as a member of a ring. -/
instance : Ring (NumK K) where
  add := (· + ·)
  add_assoc := by
    intro a b c
    show plusK (plusK a b) c = plusK a (plusK b c)
    ext <;> simp only [plusK] <;> ring
  zero := 0
  zero_add := by
    intro a
    show plusK ⟨0, 0, 0, 0⟩ a = a
    ext <;> simp only [plusK] <;> ring
  add_zero := by
    intro a
    show plusK a ⟨0, 0, 0, 0⟩ = a
    ext <;> simp only [plusK] <;> ring
  add_comm := by
    intro a b
    show plusK a b = plusK b a
    ext <;> simp only [plusK] <;> ring
  mul := (· * ·)
  left_distrib := by
    intro a b c
    show qmulK a (plusK b c) = plusK (qmulK a b) (qmulK a c)
    ext <;> simp only [plusK, qmulK] <;> ring
  right_distrib := by
    intro a b c
    show qmulK (plusK a b) c = plusK (qmulK a c) (qmulK b c)
    ext <;> simp only [plusK, qmulK] <;> ring
  zero_mul := by
    intro a
    show qmulK ⟨0, 0, 0, 0⟩ a = ⟨0, 0, 0, 0⟩
    ext <;> simp only [qmulK] <;> ring
  mul_zero := by
    intro a
    show qmulK a ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩
    ext <;> simp only [qmulK] <;> ring
  mul_assoc := by
    intro a b c
    show qmulK (qmulK a b) c = qmulK a (qmulK b c)
    ext <;> simp only [qmulK] <;> ring
  one := 1
  one_mul := by
    intro a
    show qmulK ⟨1, 0, 0, 0⟩ a = a
    ext <;> simp only [qmulK] <;> ring
  mul_one := by
    intro a
    show qmulK a ⟨1, 0, 0, 0⟩ = a
    ext <;> simp only [qmulK] <;> ring
  neg := Neg.neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := by
    intro a
    show plusK ⟨-a.r, -a.x, -a.y, -a.z⟩ a = ⟨0, 0, 0, 0⟩
    ext <;> simp only [plusK] <;> ring

end APFPaper6.TurnRuleK

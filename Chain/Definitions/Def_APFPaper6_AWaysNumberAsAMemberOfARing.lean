/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_AWaysNumberAsAMemberOfARing
title: A way's number with four whole parts as a member of a ring: its sum is the sum part by part and its product is the product of pass 61
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-21 08:43 HST: "Yes", to this seat's question "Shall I tie the typed rule of pass
 139 to these theorems next, so the chain from your ruling to the published automaton is typed end to
 end?". Def_APFPaper6_TurnRule3 (pass 61: Num4, qmul) and Def_APFPaper6_TheRuleInWholeNumbersOnAList
 (numPlus, axisUnit, sideOf).
standing: SUPPLIED. Bare data and the checks a ring asks for. It meets no declared form. It adds nothing to
 pass 61's numbers: the sum is numPlus, the product is qmul, one is the number with first part one,
 nothing is the number with every part nothing, and the reverse of a number reverses each part. That a
 way's number has four whole parts multiplied so is this seat's choice of pass 61, NOT RULED.
statement: the instances of Zero, One, Add, Mul and Neg on Num4 with those operations, and the instance of
 Ring built on them.
-/
import Definitions.Def_APFPaper6_TheRuleInWholeNumbersOnAList
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace APFPaper6.TurnRule3

/-- Nothing: every part nothing. -/
instance : Zero Num4 := ⟨⟨0, 0, 0, 0⟩⟩

/-- One: the first part one. -/
instance : One Num4 := ⟨⟨1, 0, 0, 0⟩⟩

/-- The sum, part by part. -/
instance : Add Num4 := ⟨numPlus⟩

/-- The product of pass 61. -/
instance : Mul Num4 := ⟨qmul⟩

/-- The reverse, part by part. -/
instance : Neg Num4 := ⟨fun q => ⟨-q.r, -q.x, -q.y, -q.z⟩⟩

/-- A way's number as a member of a ring: the sum is `numPlus`, the product is `qmul`. -/
instance : Ring Num4 where
  add := (· + ·)
  add_assoc := by
    intro a b c
    show numPlus (numPlus a b) c = numPlus a (numPlus b c)
    ext <;> simp only [numPlus] <;> ring
  zero := 0
  zero_add := by
    intro a
    show numPlus ⟨0, 0, 0, 0⟩ a = a
    ext <;> simp only [numPlus] <;> ring
  add_zero := by
    intro a
    show numPlus a ⟨0, 0, 0, 0⟩ = a
    ext <;> simp only [numPlus] <;> ring
  add_comm := by
    intro a b
    show numPlus a b = numPlus b a
    ext <;> simp only [numPlus] <;> ring
  mul := (· * ·)
  left_distrib := by
    intro a b c
    show qmul a (numPlus b c) = numPlus (qmul a b) (qmul a c)
    ext <;> simp only [numPlus, qmul] <;> ring
  right_distrib := by
    intro a b c
    show qmul (numPlus a b) c = numPlus (qmul a c) (qmul b c)
    ext <;> simp only [numPlus, qmul] <;> ring
  zero_mul := by
    intro a
    show qmul ⟨0, 0, 0, 0⟩ a = ⟨0, 0, 0, 0⟩
    ext <;> simp only [qmul] <;> ring
  mul_zero := by
    intro a
    show qmul a ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩
    ext <;> simp only [qmul] <;> ring
  mul_assoc := by
    intro a b c
    show qmul (qmul a b) c = qmul a (qmul b c)
    ext <;> simp only [qmul] <;> ring
  one := 1
  one_mul := by
    intro a
    show qmul ⟨1, 0, 0, 0⟩ a = a
    ext <;> simp only [qmul] <;> ring
  mul_one := by
    intro a
    show qmul a ⟨1, 0, 0, 0⟩ = a
    ext <;> simp only [qmul] <;> ring
  neg := Neg.neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := by
    intro a
    show numPlus ⟨-a.r, -a.x, -a.y, -a.z⟩ a = ⟨0, 0, 0, 0⟩
    ext <;> simp only [numPlus] <;> ring

end APFPaper6.TurnRule3

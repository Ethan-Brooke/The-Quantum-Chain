/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K1_RegionSymmetries
title: Rearranging the distinctions of a region, reading distinctions the other way, the opposite alignment, the statement that every combination of sides is held by some potential state, and a four-distinction example
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's statements of 2026-11-13 18:19 HST ("This is just a permutation of the distinctions in a
 region - every combination of sides across a family is held by some POTENTIAL state") and 18:21 HST
 ("Records come in pairs because one mark has no meaning, and two marks bring the distance between. Two marks
 is the minimum"). Def_APFPaper5_K1_AlignmentCount.
standing: definitions for a supplied MODEL of those statements. None is a declared input.
statement: rearrange sigma v is the alignment that holds, at each distinction, the side v holds at the
 distinction sigma sends it to. rename f v reads the distinctions marked by f the other way. opposite v holds
 every distinction on its other side. AllSidesHeld reads says that for every assignment of sides to the family
 some potential state reads that assignment. shift4 moves each of four distinctions to the next, the last to
 the first; twoAndTwo holds the first two on one side and the last two on the other.
-/
import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false
namespace APFPaper5.K1

/-- The alignment after the distinctions of the region are rearranged by `sigma`. -/
def rearrange {D : Type*} (sigma : D ≃ D) (v : D → Bool) : D → Bool := fun d => v (sigma d)

/-- The alignment with the distinctions marked by `f` read the other way. -/
def rename {D : Type*} (f v : D → Bool) : D → Bool := fun d => xor (f d) (v d)

/-- The alignment with every distinction on its other side. -/
def opposite {D : Type*} (v : D → Bool) : D → Bool := fun d => !(v d)

/-- Every combination of sides across the family is held by some potential state. -/
def AllSidesHeld {X D : Type*} (reads : D → X → Bool) : Prop :=
  ∀ v : D → Bool, ∃ x : X, ∀ d : D, reads d x = v d

/-- Four distinctions, each moved to the next and the last to the first. -/
def shift4 : Fin 4 ≃ Fin 4 where
  toFun i := i + 1
  invFun i := i + 3
  left_inv := by intro i; revert i; decide
  right_inv := by intro i; revert i; decide

/-- The first two of four distinctions on one side, the last two on the other. -/
def twoAndTwo : Fin 4 → Bool := fun i => decide (i.val < 2)

end APFPaper5.K1

/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_pickup_statements_for_link_geometry_and_receiver_execution
title: Pickup in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Pickup142.lean and its original source and build records.
statement: Establishes pickup results for link geometry and receiver execution, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_ThePickupForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Pickup142

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWays APFPaper6.TwoWaysGrid

open Seeker.Native142 Seeker.Patterns139 APFSib.Links

open APFOne.TicksBeforePair (site)

theorem dead (L : LinksQ) (n : Nat) (p : V3) (h : reaches n p = false) : value L n p = zeroJ := by
  induction n generalizing p with
  | zero =>
    have h0 : p ≠ site := by simpa [reaches] using h
    simp [value,seed,h0]
  | succ n ih =>
    simp only [reaches,Bool.or_eq_false_iff] at h
    change combine _ _ _ _ = _
    rw [ih _ h.1, ih _ h.2, zeroCombine]

private theorem choices : ∀ j : ZMod 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide

private theorem pow1 (v : Num4) : iPow 1 v = iTurn v := rfl

private theorem pow2 (v : Num4) : iPow 2 v = iTurn (iTurn v) := rfl

private theorem pow3 (v : Num4) : iPow 3 v = iTurn (iTurn (iTurn v)) := rfl

theorem throughUpper (a b : ZMod 4) (v : Num4) :
    combine a b (v,zeroN) zeroJ = (iPow a v,zeroN) := by
  rcases choices a with rfl | rfl | rfl | rfl <;>
    rcases choices b with rfl | rfl | rfl | rfl <;> cases v <;>
    norm_num [combine,swapJ,zeroJ,iPow_zero,pow1,pow2,pow3,iTurn,turnInPlace,qmul,trueFrom,
      APFPaper6.MarkWorld.relay]

theorem intoLower (a b : ZMod 4) (J : Joint2) (v : Num4) :
    (combine a b J (v,zeroN)).2 = iPow b v := by
  rcases choices b with rfl | rfl | rfl | rfl <;> cases v <;>
    norm_num [combine,swapJ,zeroJ,iPow_zero,pow1,pow2,pow3,iTurn,turnInPlace,qmul,trueFrom,
      APFPaper6.MarkWorld.relay]

theorem lower (A : ℤ → ℤ → ZMod 4) :
    (value (links A) 6 point).2 = iPow (A 0 1) startRow := by
  let L := links A
  have s1 : value L 1 ⟨0,1,0⟩ = (startRow,zeroN) := by
    change combine (L 1 ⟨0,0,0⟩) (-L 1 ⟨0,1,0⟩) (value L 0 ⟨0,0,0⟩) (value L 0 ⟨0,2,0⟩) = _
    rw [dead L 0 ⟨0,2,0⟩ (by decide +kernel)]
    change combine (L 1 ⟨0,0,0⟩) (-L 1 ⟨0,1,0⟩) (seed site) zeroJ = _
    simp [L,links,primitive]; decide +kernel
  have s2 : value L 2 ⟨0,1,1⟩ = (startRow,zeroN) := by
    change combine (L 2 ⟨0,1,0⟩) (-L 2 ⟨0,1,1⟩) (value L 1 ⟨0,1,0⟩) (value L 1 ⟨0,1,2⟩) = _
    rw [s1,dead _ _ _ (by decide +kernel),throughUpper]
    rfl
  have s3 : value L 3 ⟨1,1,1⟩ = (startRow,zeroN) := by
    change combine (L 0 ⟨0,1,1⟩) (-L 0 ⟨1,1,1⟩) (value L 2 ⟨0,1,1⟩) (value L 2 ⟨2,1,1⟩) = _
    rw [s2,dead _ _ _ (by decide +kernel),throughUpper]
    rfl
  have s4 : value L 4 ⟨1,2,1⟩ = (iPow (A 0 1) startRow,zeroN) := by
    change combine (L 1 ⟨1,1,1⟩) (-L 1 ⟨1,2,1⟩) (value L 3 ⟨1,1,1⟩) (value L 3 ⟨1,3,1⟩) = _
    rw [s3,dead _ _ _ (by decide +kernel),throughUpper]
    simp [L,links,primitive]
  have s5 : value L 5 ⟨1,2,2⟩ = (iPow (A 0 1) startRow,zeroN) := by
    change combine (L 2 ⟨1,2,1⟩) (-L 2 ⟨1,2,2⟩) (value L 4 ⟨1,2,1⟩) (value L 4 ⟨1,2,3⟩) = _
    rw [s4,dead _ _ _ (by decide +kernel),throughUpper]
    rfl
  change (combine (L 0 ⟨-1,2,2⟩) (-L 0 point) (value L 5 ⟨-1,2,2⟩) (value L 5 ⟨1,2,2⟩)).2 = _
  rw [s5,intoLower]
  simp [L,links,iPow_zero]

theorem live (A : ℤ → ℤ → ZMod 4) :
    let r := (value (links A) 6 point).2
    r.r ≠ 0 ∨ r.x ≠ 0 := by
  rw [lower]
  generalize A 0 1 = j
  fin_cases j <;> decide +kernel

theorem openPickup (A : ℤ → ℤ → ZMod 4) : openFirstAt point false (state 6 (links A)) := by
  rw [openIff]
  change (value (links A) 6 point).2 ≠ zeroN
  intro hz
  have hl := live A
  rw [hz] at hl
  rcases hl with h | h <;> exact h rfl

theorem prepared (A : ℤ → ℤ → ZMod 4) :
    madeFirstF point false (state 6 (links A)) = slice (ready A) := by
  funext p q
  by_cases hp : p = point <;> by_cases hq : q = site <;>
    simp [madeFirstF,state,slice,ready,hp,hq,gainFirst,zeroJ]

end Seeker.Pickup142

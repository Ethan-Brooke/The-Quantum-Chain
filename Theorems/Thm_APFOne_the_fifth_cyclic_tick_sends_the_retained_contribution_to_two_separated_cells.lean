/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_the_fifth_cyclic_tick_sends_the_retained_contribution_to_two_separated_cells
title: The fifth cyclic tick sends the retained contribution to two separated cells
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Seeker's native tree port, carried whole: MSG_seeker_076 (2026-12-08 18:37 Pacific),
 package seeker_076_fifth_tick_and_row_phase.zip (sha256
 43b3962bdfc5f77eb1def327a37b0ea62366aa5bcb145fd65be79c549c36bbaf), this file's code sha256
 286d8bef5aad3485f89d625e39e645885393283a745bfd1d010c6eb4041a93f1; matched at Sib's seat (Sib 273, section 1). The
 Seeker asks this seat to take the clean candidates into the assembly with row numbers. The author to this seat,
 2026-12-08 19:16 Pacific: "proceed". Row 512.
status: CARRIED. Every declaration and proof below this header is the Seeker's own, byte for byte; only this header
 is added. Proved as stated, about the supplied one world. Nothing is derived from the inputs.
statement: in words. (flyAdds, twoUnits, pairAt) The ticks add, and their effect on the two units at a cell.
 (southFeed, northFeed, southOutside, northOutside, southOutput, northOutput, twoFeeders, twoDarkIff) At the fifth
 cyclic tick the retained contribution goes to the two separated cells (-1, 0, -2) and (-1, 0, 2), fed from two
 cells, and both are dark exactly when the second slot is nought. (clock) This is the original clock's execution.
note: Beside the chain: no end imports it. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheCellsAtTheFifthCyclicTick
/-
The fifth tick in the original cyclic second leg. The input is a held
opposed pair. Every field is evaluated on the unmasked native word.
-/
import Theorems.Thm_APFOne_the_original_sixth_tick_carries_the_free_test_in_one_incoming_channel_and_the_reference_in_the_other

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFPaper6.MarkGrid (onlyAt)
open APFSib.EveryTickWordSpreads (runTicks)
open APFSib.Links APFOne.TheHandOfAPlace APFOne.SixTicksHome APFOne.OpposedHome
open APFOne.AWaysCarrying APFOne.SibsCarryingByComplexMultiples
namespace APFOne.FifthCyclicTick

private theorem toWorld (l : List (Fin 3)) (F : V3 → Num4) :
    runTicks tubeLinks l F = runW tubeLinks (l.map WorldStep.tick) F := by
  induction l generalizing F with
  | nil => rfl
  | cons k l ih => exact ih _

theorem flyAdds (n : ℕ) (q : V3) (u v : Num4) :
    fly n q (add4 u v) = add4 (fly n q u) (fly n q v) := by
  have h : onlyAt home (add4 u v) = fun p => add4 (onlyAt home u p) (onlyAt home v p) := by
    funext p
    simp only [onlyAt]
    split <;> rfl
  simp only [fly,toWorld,h,every_run_adds]

theorem twoUnits (n : ℕ) (q : V3) (s : Bool) (x y : ℤ) :
    fly n q (slot s x y) =
      mix x y (fly n q (slot s 1 0)) (fly n q (slot s 0 1)) := by
  let f := fly n q
  let a := f (slot s 1 0)
  let b := f (slot s 0 1)
  change f _ = mix _ _ a b
  have f0 : f (slot s 0 0) = ⟨0,0,0,0⟩ := by
    have z := flyAdds n q (slot s 0 0) (slot s 0 0)
    have e : add4 (slot s 0 0) (slot s 0 0) = slot s 0 0 := by cases s <;> rfl
    rw [e] at z
    change f (slot s 0 0) = add4 (f (slot s 0 0)) (f (slot s 0 0)) at z
    generalize f (slot s 0 0) = v at z ⊢
    cases v
    simp [add4,Num4.mk.injEq] at z ⊢
    omega
  have addStep (x y i j : ℤ) : f (slot s (x+i) (y+j)) = add4 (f (slot s x y)) (f (slot s i j)) := by
    rw [show slot s (x+i) (y+j) = add4 (slot s x y) (slot s i j) by cases s <;> rfl]
    exact flyAdds _ _ _ _
  have cancel (v t w : Num4) : add4 v w = add4 t w ↔ v = t := by
    cases v; cases t; cases w
    simp [add4,Num4.mk.injEq]
  have xs (x : ℤ) : mix (x+1) 0 a b = add4 (mix x 0 a b) a := by
    apply Num4.ext <;> simp [mix,add4,add_mul]
  have ys (x y : ℤ) : mix x (y+1) a b = add4 (mix x y a b) b := by
    apply Num4.ext <;> simp [mix,add4,add_mul,add_assoc]
  revert y
  apply generate
  · revert x
    apply generate
    · simpa [mix] using f0
    · intro x
      have eq := addStep x 0 1 0
      simp only [zero_add] at eq
      rw [eq,xs]
      exact cancel _ _ _
  · intro y
    have eq := addStep x y 0 1
    simp only [add_zero] at eq
    rw [eq,ys]
    exact cancel _ _ _

theorem pairAt (n : ℕ) (q : V3) (r x y z : ℤ) :
    stage n (held r x y z) home q =
      (fly n q (slot true r x),fly n q (slot false y z)) := by
  let j := held r x y z
  have p : (fun p => (onlyAtJ home home j home p).1) = onlyAt home j.1 := by
    funext p
    by_cases h : p = home <;> simp [onlyAtJ,onlyAt,h]
    rfl
  have t : (fun p => (onlyAtJ home home j home p).2) = onlyAt home j.2 := by
    funext p
    by_cases h : p = home <;> simp [onlyAtJ,onlyAt,h]
    rfl
  change along false _ (onlyAtJ home home j) home q = _
  rw [secondSlice,p,t]
  rfl

theorem southFeed (r x y z : ℤ) :
    stage 4 (held r x y z) home (place (-1)) =
      (mix r x ⟨-1,0,0,-1⟩ ⟨0,-1,1,0⟩, mix y z ⟨0,-1,-1,0⟩ ⟨1,0,0,-1⟩) := by
  rw [pairAt,twoUnits 4 _ true r x,twoUnits 4 _ false y z]
  have h0 : fly 4 (place (-1)) (slot true 1 0) = ⟨-1,0,0,-1⟩ := rfl
  have h1 : fly 4 (place (-1)) (slot true 0 1) = ⟨0,-1,1,0⟩ := rfl
  have h2 : fly 4 (place (-1)) (slot false 1 0) = ⟨0,-1,-1,0⟩ := rfl
  have h3 : fly 4 (place (-1)) (slot false 0 1) = ⟨1,0,0,-1⟩ := rfl
  rw [h0,h1,h2,h3]

theorem northFeed (r x y z : ℤ) :
    stage 4 (held r x y z) home (place (1)) =
      (mix r x ⟨0,1,1,0⟩ ⟨-1,0,0,1⟩, mix y z ⟨-1,0,0,-1⟩ ⟨0,-1,1,0⟩) := by
  rw [pairAt,twoUnits 4 _ true r x,twoUnits 4 _ false y z]
  have h0 : fly 4 (place (1)) (slot true 1 0) = ⟨0,1,1,0⟩ := rfl
  have h1 : fly 4 (place (1)) (slot true 0 1) = ⟨-1,0,0,1⟩ := rfl
  have h2 : fly 4 (place (1)) (slot false 1 0) = ⟨-1,0,0,-1⟩ := rfl
  have h3 : fly 4 (place (1)) (slot false 0 1) = ⟨0,-1,1,0⟩ := rfl
  rw [h0,h1,h2,h3]

theorem southOutside (r x y z : ℤ) :
    stage 4 (held r x y z) home (place (-3)) =
      (mix r x ⟨0,0,0,0⟩ ⟨0,0,0,0⟩, mix y z ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) := by
  rw [pairAt,twoUnits 4 _ true r x,twoUnits 4 _ false y z]
  have h0 : fly 4 (place (-3)) (slot true 1 0) = ⟨0,0,0,0⟩ := rfl
  have h1 : fly 4 (place (-3)) (slot true 0 1) = ⟨0,0,0,0⟩ := rfl
  have h2 : fly 4 (place (-3)) (slot false 1 0) = ⟨0,0,0,0⟩ := rfl
  have h3 : fly 4 (place (-3)) (slot false 0 1) = ⟨0,0,0,0⟩ := rfl
  rw [h0,h1,h2,h3]

theorem northOutside (r x y z : ℤ) :
    stage 4 (held r x y z) home (place (3)) =
      (mix r x ⟨0,0,0,0⟩ ⟨0,0,0,0⟩, mix y z ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) := by
  rw [pairAt,twoUnits 4 _ true r x,twoUnits 4 _ false y z]
  have h0 : fly 4 (place (3)) (slot true 1 0) = ⟨0,0,0,0⟩ := rfl
  have h1 : fly 4 (place (3)) (slot true 0 1) = ⟨0,0,0,0⟩ := rfl
  have h2 : fly 4 (place (3)) (slot false 1 0) = ⟨0,0,0,0⟩ := rfl
  have h3 : fly 4 (place (3)) (slot false 0 1) = ⟨0,0,0,0⟩ := rfl
  rw [h0,h1,h2,h3]

theorem southOutput (r x y z : ℤ) :
    stage 5 (held r x y z) home (place (-2)) =
      (mix r x ⟨0,0,-2,0⟩ ⟨0,0,0,-2⟩, mix y z ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) := by
  rw [pairAt,twoUnits 5 _ true r x,twoUnits 5 _ false y z]
  have h0 : fly 5 (place (-2)) (slot true 1 0) = ⟨0,0,-2,0⟩ := rfl
  have h1 : fly 5 (place (-2)) (slot true 0 1) = ⟨0,0,0,-2⟩ := rfl
  have h2 : fly 5 (place (-2)) (slot false 1 0) = ⟨0,0,0,0⟩ := rfl
  have h3 : fly 5 (place (-2)) (slot false 0 1) = ⟨0,0,0,0⟩ := rfl
  rw [h0,h1,h2,h3]

theorem northOutput (r x y z : ℤ) :
    stage 5 (held r x y z) home (place (2)) =
      (mix r x ⟨0,2,0,0⟩ ⟨-2,0,0,0⟩, mix y z ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) := by
  rw [pairAt,twoUnits 5 _ true r x,twoUnits 5 _ false y z]
  have h0 : fly 5 (place (2)) (slot true 1 0) = ⟨0,2,0,0⟩ := rfl
  have h1 : fly 5 (place (2)) (slot true 0 1) = ⟨-2,0,0,0⟩ := rfl
  have h2 : fly 5 (place (2)) (slot false 1 0) = ⟨0,0,0,0⟩ := rfl
  have h3 : fly 5 (place (2)) (slot false 0 1) = ⟨0,0,0,0⟩ := rfl
  rw [h0,h1,h2,h3]

theorem twoFeeders (r x y z : ℤ) (v : (y,z) ≠ ((0,0) : ℤ × ℤ)) :
    stage 4 (held r x y z) home (place (-1)) ≠ zeroJ ∧
    stage 4 (held r x y z) home (place 1) ≠ zeroJ ∧
    stage 4 (held r x y z) home (place (-3)) = zeroJ ∧
    stage 4 (held r x y z) home (place 3) = zeroJ := by
  rw [southFeed,northFeed,southOutside,northOutside]
  simp [mix,zeroJ,Num4.ext_iff,Prod.mk.injEq] at v ⊢
  omega

theorem twoDarkIff (r x y z : ℤ) :
    (stage 5 (held r x y z) home (place (-2)) = zeroJ ↔ r = 0 ∧ x = 0) ∧
    (stage 5 (held r x y z) home (place 2) = zeroJ ↔ r = 0 ∧ x = 0) := by
  rw [southOutput,northOutput]
  simp [zeroJ,mix,Num4.ext_iff]
  tauto

open APFPaper1.Continuation APFOne.TicksAsWords APFOne.Quarter
theorem clock (b : APFOne.MCtx) (x : StQ ((0,0),b)) (j : Joint2)
    (links : x.1.2.2 = tubeLinks) (start : x.1.1.2 = onlyAtJ home home j) :
    ∃ (y : StQ ((0,1),b)) (z : StQ ((0,2),b)) (w : StQ ((0,0),b)),
      Executes stepQO (ticksSecond b (0,0) 4) x y ∧
      Executes stepQO (ticksSecond b (0,1) 1) y z ∧
      Executes stepQO (ticksSecond b (0,2) 1) z w ∧
      Executes stepQO (ticksSecond b (0,0) 6) x w ∧
      y.1.1.2 = stage 4 j ∧ z.1.1.2 = stage 5 j ∧ w.1.1.2 = stage 6 j ∧
      y.1.1.1 = x.1.1.1 ∧ z.1.1.1 = x.1.1.1 ∧ w.1.1.1 = x.1.1.1 ∧
      y.2 = x.2 ∧ z.2 = x.2 ∧ w.2 = x.2 := by
  rcases x with ⟨⟨⟨book,F⟩,L,R⟩,mem⟩
  change R = tubeLinks at links
  change F = onlyAtJ home home j at start
  subst R F
  exact ⟨(((book,stage 4 j),L,tubeLinks),mem),(((book,stage 5 j),L,tubeLinks),mem),
    (((book,stage 6 j),L,tubeLinks),mem),
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,
    ⟨_,⟨trivial,rfl⟩,rfl⟩,⟨_,⟨trivial,rfl⟩,rfl⟩,
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end APFOne.FifthCyclicTick

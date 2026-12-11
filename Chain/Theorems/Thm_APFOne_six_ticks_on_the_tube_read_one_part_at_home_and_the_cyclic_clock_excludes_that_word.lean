/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_six_ticks_on_the_tube_read_one_part_at_home_and_the_cyclic_clock_excludes_that_word
title: Six ticks on the tube form read one part at home, and the cyclic clock excludes that word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Seeker's native tree port, carried whole: MSG_seeker_074B (2026-12-08 17:14 Pacific),
 package seeker_074B_native_tree_ports_2026-12-08.zip (sha256
 455a9f723af9819a1be16281c1e29edab3826372c44e147ec19ce766c2a4fc82), this file's code sha256
 6683e0528b7323f4c2150335f66cb39b6cc0dd1f0dbb27816b4af7a29dd2e540; matched at Sib's seat: her tree carries the same
 bytes, published at commit 7f6ce120 (Sib 271). The Seeker asks this seat to take the clean candidates into the
 assembly with row numbers. The author to this seat, 2026-12-08 19:16 Pacific: "proceed". Row 507.
status: CARRIED. Every declaration and proof below this header is the Seeker's own, byte for byte; only this header
 is added. Proved as stated, about the supplied one world. Nothing is derived from the inputs.
statement: in words. (viaWorld, adds, units, formula) The six free ticks read at home add, and take (r, x, y, z) to
 (2x, -2r, 2x, -2r). (killed) A number is sent to nought exactly when r = 0 and x = 0. (cycleLength, excluded) A
 clock word from any phase has its length, and is never the free list 0 0 1 0 0 1. Scope, as the Seeker gives it:
 the free list of ticks.
note: Beside the chain: no end imports it. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
/-
Seeker, W-04 integration candidate, 8 December 2026. Sib 262's table
on all integer inputs, by the tree's additivity. No physical read claimed.
-/
import Definitions.Def_APFOne_SixTicksHomeOnTheTubeAndTheCyclicClock
import Theorems.Thm_APFOne_Sibs_hand_through_any_links_every_one_of_the_worlds_own_steps_goes_with_the_common_knock_so_a_ways_carrying_goes_with_the_knock_and_not_its_reverse_and_adds

set_option autoImplicit false
open APFPaper6.TurnRule3 APFOne.AWaysCarrying
open APFOne.TheHandOfAPlace APFOne.SibsCarryingByComplexMultiples
namespace APFOne.SixTicksHome

theorem viaWorld (q : Num4) :
    readHome q = carryOne tubeLinks (axes.map WorldStep.tick) home q := by rfl

theorem adds (u v : Num4) : readHome (add4 u v) = add4 (readHome u) (readHome v) := by
  rw [viaWorld,viaWorld,viaWorld,a_ways_carrying_adds]

theorem units :
    readHome ⟨1,0,0,0⟩ = ⟨0,-2,0,-2⟩ ∧ readHome ⟨0,1,0,0⟩ = ⟨2,0,2,0⟩ ∧
    readHome ⟨0,0,1,0⟩ = ⟨0,0,0,0⟩ ∧ readHome ⟨0,0,0,1⟩ = ⟨0,0,0,0⟩ := by decide

theorem generate (P : ℤ → Prop) (h : P 0) (step : ∀ n, P (n+1) ↔ P n) : ∀ n, P n := by
  intro n
  induction n using Int.induction_on with
  | zero => exact h
  | succ i ih => exact (step _).mpr ih
  | pred i ih => exact (step _).mp (by simpa using ih)

theorem formula (r x y z : ℤ) :
    readHome ⟨r,x,y,z⟩ = ⟨2*x,-2*r,2*x,-2*r⟩ := by
  have one (a b c d : ℤ) (u : Num4) (h : readHome ⟨a,b,c,d⟩ = u)
      (hu : u = (⟨2*b,-2*a,2*b,-2*a⟩ : Num4)) (i j k l : ℤ) :
      readHome ⟨i+a,j+b,k+c,l+d⟩ = ⟨2*(j+b),-2*(i+a),2*(j+b),-2*(i+a)⟩ ↔
      readHome ⟨i,j,k,l⟩ = ⟨2*j,-2*i,2*j,-2*i⟩ := by
    rw [show (⟨i+a,j+b,k+c,l+d⟩ : Num4) = add4 ⟨i,j,k,l⟩ ⟨a,b,c,d⟩ from rfl,adds,h,hu]
    generalize readHome _ = v
    cases v
    simp only [add4, Num4.mk.injEq]
    omega
  revert z
  apply generate
  · revert y
    apply generate
    · revert x
      apply generate
      · revert r
        apply generate
        · decide
        · intro n
          simpa using one 1 0 0 0 _ units.1 rfl n 0 0 0
      · intro n
        simpa using one 0 1 0 0 _ units.2.1 rfl r n 0 0
    · intro n
      simpa using one 0 0 1 0 _ units.2.2.1 rfl r x n 0
  · intro n
    simpa using one 0 0 0 1 _ units.2.2.2 rfl r x y n

theorem killed (r x y z : ℤ) : readHome ⟨r,x,y,z⟩ = ⟨0,0,0,0⟩ ↔ r = 0 ∧ x = 0 := by
  rw [formula,Num4.mk.injEq]
  omega

theorem cycleLength (k : Fin 3) (n : ℕ) : (cycleFrom k n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cycleFrom,ih]

theorem excluded (k : Fin 3) (n : ℕ) : cycleFrom k n ≠ axes := by
  intro eq
  have h : n = 6 := (cycleLength k n).symm.trans (congrArg List.length eq)
  subst n
  exact (by decide : ∀ k, cycleFrom k 6 ≠ axes) k eq

end APFOne.SixTicksHome

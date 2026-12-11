/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_the_opposed_slots_carry_their_relative_product_and_each_way_is_open_exactly_when_it_is_nonzero
title: The opposed slots carry their relative product, and each way is open exactly when it is nonzero
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Seeker's native tree port, carried whole: MSG_seeker_074B (2026-12-08 17:14 Pacific),
 package seeker_074B_native_tree_ports_2026-12-08.zip (sha256
 455a9f723af9819a1be16281c1e29edab3826372c44e147ec19ce766c2a4fc82), this file's code sha256
 f990d4f2e2bc4d4f447e97a5915572d2402f22c74c6484d33bca840d1d0d741d; matched at Sib's seat: her tree carries the same
 bytes, published at commit 7f6ce120 (Sib 271). The Seeker asks this seat to take the clean candidates into the
 assembly with row numbers. The author to this seat, 2026-12-08 19:16 Pacific: "proceed". Row 509.
status: CARRIED. Every declaration and proof below this header is the Seeker's own, byte for byte; only this header
 is added. Proved as stated, about the supplied one world. Nothing is derived from the inputs.
statement: in words. (positions, bothSlots) The opposed slots at the tie read the relative product.
 (openIffRelative) Each way is open exactly when the relative product is not nought. (tickUnits, tickAdds, twoAxes,
 againAt, recurrence, secondValues) The six cyclic ticks 1 2 0 1 2 0 on the second way add, and take the opposed
 projection to ((-2 - 2i) u, -4i v), with the second values by recurrence.
note: Beside the chain: no end imports it. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
/-
Seeker · Native proof on the opposed joint. No Seeker imports or service hypotheses.
-/
import Definitions.Def_APFOne_TheRelativeProductOfTwoOpposedSlotsAndTheNextSixCyclicTicks
import Theorems.Thm_APFOne_the_same_six_ticks_on_opposite_ways_test_opposite_slots_of_the_held_joint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFPaper6.TwoWays (Joint2 firstOpen secondOpen gainFirst)
open APFPaper6.MarkWorld (SideOpen)
open APFPaper1.RecordOccupant APFOne.ByTheTie APFB06.ByTheTie
open APFOne.SixTicksHome APFOne.AWaysCarrying APFOne.SibsCarryingByComplexMultiples
open APFOne.TheHandOfAPlace
open APFPaper6.MarkGrid (onlyAt)
namespace APFOne.OpposedHome

theorem positions (a b c d : ℤ) (x : Two) :
    x ∈ allowed (foundInTurn (held a b c d)) theTie ↔
      (x 0 = true ∧ x 1 = false ∧ (a,b) ≠ ((0,0) : ℤ × ℤ)) ∨
      (x 0 = false ∧ x 1 = true ∧ (c,d) ≠ ((0,0) : ℤ × ℤ)) := by
  cases h : x 0 <;> cases k : x 1 <;>
    simp [APFPaper1.RecordOccupant.allowed,theTie,foundInTurn,held,h,k,firstOpen,
      gainFirst,secondOpen,SideOpen,Num4.ext_iff] <;> tauto


theorem bothSlots (a b c d : ℤ) (i : Fin 2) :
    openWay (held a b c d) i ↔
      (a,b) ≠ ((0,0) : ℤ × ℤ) ∧ (c,d) ≠ ((0,0) : ℤ × ℤ) := by
  constructor
  · rintro ⟨⟨x,h,u⟩,⟨y,k,v⟩⟩
    change x i = true at u
    change y i = false at v
    rw [positions] at h k
    fin_cases i <;> simp_all
  · rintro ⟨l,r⟩
    have u := (positions a b c d leftSide).mpr (.inl ⟨rfl,rfl,l⟩)
    have v := (positions a b c d rightSide).mpr (.inr ⟨rfl,rfl,r⟩)
    fin_cases i
    · exact ⟨⟨_,u,rfl⟩,⟨_,v,rfl⟩⟩
    · exact ⟨⟨_,v,rfl⟩,⟨_,u,rfl⟩⟩

theorem openIffRelative (a b c d : ℤ) (i : Fin 2) :
    openWay (held a b c d) i ↔
      relative (held a b c d) ≠ (0,0) := by
  rw [bothSlots]
  simp only [relative,held,ne_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨u,v⟩ ⟨h,k⟩
    have e : (a*a+b*b)*(c*c+d*d) = 0 := by
      linear_combination (a*c+b*d) * h + (b*c-a*d) * k
    rcases mul_eq_zero.mp e with f|f
    · exact u ⟨by nlinarith [sq_nonneg b],by nlinarith [sq_nonneg a]⟩
    · exact v ⟨by nlinarith [sq_nonneg d],by nlinarith [sq_nonneg c]⟩
  · intro h
    constructor
    · rintro ⟨rfl,rfl⟩
      simp at h
    · rintro ⟨rfl,rfl⟩
      simp at h

theorem tickUnits :
    atSix ⟨1,0,0,0⟩ = ⟨0,-4,2,2⟩ ∧ atSix ⟨0,1,0,0⟩ = ⟨4,0,-2,2⟩ ∧
    atSix ⟨0,0,1,0⟩ = ⟨0,0,-2,-2⟩ ∧ atSix ⟨0,0,0,1⟩ = ⟨0,0,2,-2⟩ := by decide

theorem tickAdds (u v : Num4) : atSix (add4 u v) = add4 (atSix u) (atSix v) :=
  a_ways_carrying_adds tubeLinks ((cycleFrom 0 6).map WorldStep.tick) home u v

theorem twoAxes (r x y z : ℤ) :
    atSix ⟨r,x,0,0⟩ = ⟨4*x,-4*r,2*r-2*x,2*r+2*x⟩ ∧
    atSix ⟨0,0,y,z⟩ = ⟨0,0,2*z-2*y,-2*y-2*z⟩ := by
  have step (q e u v : Num4) (h : atSix e = u) :
      atSix (add4 q e) = add4 v u ↔ atSix q = v := by
    rw [tickAdds,h]
    generalize atSix _ = w
    cases w
    cases v
    simp [add4,Num4.mk.injEq]
  constructor
  · revert x
    apply generate
    · revert r
      apply generate
      · decide
      · intro n
        simpa [add4,mul_add,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using
          step ⟨n,0,0,0⟩ _ _ ⟨0,-4*n,2*n,2*n⟩ tickUnits.1
    · intro n
      simpa [add4,mul_add,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using
        step ⟨r,n,0,0⟩ _ _ ⟨4*n,-4*r,2*r-2*n,2*r+2*n⟩ tickUnits.2.1
  · revert z
    apply generate
    · revert y
      apply generate
      · decide
      · intro n
        simpa [add4,mul_add,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using
          step ⟨0,0,n,0⟩ _ _ ⟨0,0,-(2*n),-2*n⟩ tickUnits.2.2.1
    · intro n
      simpa [add4,mul_add,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using
        step ⟨0,0,y,n⟩ _ _ ⟨0,0,2*n-2*y,-2*y-2*n⟩ tickUnits.2.2.2

theorem againAt (J : Joint2) :
    again J = gainPair false (atSix J.1, atSix J.2) := by
  rw [again,secondSlice]
  have a : (fun p => (onlyAtJ home home J home p).1) = onlyAt home J.1 := by
    funext p
    by_cases h : p = home <;> simp [onlyAtJ,onlyAt,h]
    rfl
  have b : (fun p => (onlyAtJ home home J home p).2) = onlyAt home J.2 := by
    funext p
    by_cases h : p = home <;> simp [onlyAtJ,onlyAt,h]
    rfl
  rw [a,b]
  rfl



theorem recurrence (r x y z : ℤ) :
    again (held r x y z) = held (2*x-2*r) (-2*r-2*x) (4*z) (-4*y) := by
  rw [againAt,held,(twoAxes y z r x).1,(twoAxes y z r x).2]
  rfl

theorem secondValues :
    again (held 0 0 0 4) = held 0 0 16 0 ∧
    again (held (-4) (-4) 0 4) = held 0 16 16 0 ∧
    relative (held 0 16 16 0) = (0,256) := by
  rw [recurrence,recurrence]
  exact ⟨rfl,rfl,rfl⟩

end APFOne.OpposedHome

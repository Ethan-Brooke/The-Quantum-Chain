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

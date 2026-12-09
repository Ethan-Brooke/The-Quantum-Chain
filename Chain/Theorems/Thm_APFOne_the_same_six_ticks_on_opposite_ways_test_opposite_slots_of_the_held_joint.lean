/-
Seeker · T1a,b after Sib 262 and 263 · 8 December 2026.
Free lists of axes only. The two held inputs are values here.
-/
import Definitions.Def_APFOne_OpposedSlotsOfAJointAndListedTicksOnEitherWay
import Theorems.Thm_APFOne_six_ticks_on_the_tube_read_one_part_at_home_and_the_cyclic_clock_excludes_that_word

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.TheHandOfAPlace APFOne.SixTicksHome
open APFPaper6.MarkGrid (onlyAt)
open APFSib.EveryTickWordSpreads (runTicks)
namespace APFOne.OpposedHome

theorem firstSlice (l : List (Fin 3)) (F : JField) (p q : V3) :
    along true l F p q = swapJ
      (runTicks tubeLinks l (fun a => (swapJ (F a q)).1) p,
       runTicks tubeLinks l (fun a => (swapJ (F a q)).2) p) := by
  induction l generalizing F with
  | nil => rfl
  | cons k l ih =>
    simp only [along,if_true,ih,runTicks]
    rfl

theorem secondSlice (l : List (Fin 3)) (F : JField) (p q : V3) :
    along false l F p q =
      (runTicks tubeLinks l (fun a => (F p a).1) q,
       runTicks tubeLinks l (fun a => (F p a).2) q) := by
  induction l generalizing F with
  | nil => rfl
  | cons k l ih =>
    simp only [along,Bool.false_eq_true,if_false,ih,runTicks]
    rfl

theorem firstAt (J : Joint2) :
    opposedAtHome true J = gainPair false
      (swapJ (readHome (swapJ J).1, readHome (swapJ J).2)) := by
  have eq : (fun p => swapJ (onlyAtJ home home J p home)) =
      fun p => if p = home then swapJ J else zeroJ := by
    funext p
    by_cases h : p = home <;> simp [onlyAtJ,h]
    rfl
  rw [opposedAtHome,firstSlice]
  have a : (fun p => (swapJ (onlyAtJ home home J p home)).1) = onlyAt home (swapJ J).1 := by
    funext p
    rw [congrFun eq p]
    unfold onlyAt
    split <;> rfl
  have b : (fun p => (swapJ (onlyAtJ home home J p home)).2) = onlyAt home (swapJ J).2 := by
    funext p
    rw [congrFun eq p]
    unfold onlyAt
    split <;> rfl
  rw [a,b]
  rfl

theorem secondAt (J : Joint2) :
    opposedAtHome false J = gainPair false (readHome J.1, readHome J.2) := by
  rw [opposedAtHome,secondSlice]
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

theorem firstFormula (r x y z : ℤ) :
    opposedAtHome true (held r x y z) = held (2*x) (-2*r) 0 0 := by
  rw [firstAt]
  simp [held,swapJ,gainPair,formula]

theorem secondFormula (r x y z : ℤ) :
    opposedAtHome false (held r x y z) = held 0 0 (2*z) (-2*y) := by
  rw [secondAt]
  simp [held,gainPair,formula]

theorem firstKernel (r x y z : ℤ) :
    opposedAtHome true (held r x y z) = zeroJ ↔ r = 0 ∧ x = 0 := by
  rw [firstFormula]
  constructor
  · intro e
    have a := congrArg (fun q : Joint2 => q.1.y) e
    have b := congrArg (fun q : Joint2 => q.1.z) e
    change 2*x = 0 at a
    change -2*r = 0 at b
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

theorem twoFinishes :
    opposedAtHome true (held 0 0 16 0) = zeroJ ∧
    opposedAtHome true (held 0 16 16 0) = held 32 0 0 0 ∧
    opposedAtHome false (held 0 0 16 0) = held 0 0 0 (-32) ∧
    opposedAtHome false (held 0 16 16 0) = held 0 0 0 (-32) := by
  rw [firstFormula,firstFormula,secondFormula,secondFormula]
  exact ⟨rfl,rfl,rfl,rfl⟩

end APFOne.OpposedHome

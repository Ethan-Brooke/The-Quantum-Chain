/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_the_locality_statements_for_oriented_square_readings
title: Locality in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Locality143.lean and its original source and build records.
statement: Native eleven-tick target depends on planar counts only on this small rectangle. There is no restriction on the field pattern outside it.
-/
import Definitions.Def_APFSeeker_TheLocalityForOrientedSquareReadings

set_option autoImplicit false

namespace Seeker.Locality143

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open APFOne.Quarter APFSib.Links

open Native142 (combine next)

open SignProbe143 (seed value)

open Trial142 (clock)

private theorem dark (L : LinksQ) (n : Nat) (p : V3) (off : live n p = false) :
    value L n p = zeroJ := by
  induction n generalizing p with
  | zero => simpa [value,seed,live] using (if_neg (show p ≠ Pickup142.point from of_decide_eq_false off) :
      (if p = Pickup142.point then (Pickup142.zeroN,Pickup142.startRow) else zeroJ) = zeroJ)
  | succ n ih =>
    obtain ⟨a,b⟩ := Bool.or_eq_false_iff.mp off
    rw [value,next,ih _ a,ih _ b,Native142.zeroCombine]

private theorem combineAgree {a b c d : ZMod 4} (j k : Joint2)
    (left : a = c ∨ j = zeroJ) (right : b = d ∨ k = zeroJ) :
    combine a b j k = combine c d j k := by
  rcases left with rfl | rfl <;> rcases right with rfl | rfl
  · rfl
  · unfold combine
    have h (n : ZMod 4) : iPow n (APFPaper6.MarkWorld.relay (swapJ zeroJ).1) = ⟨0,0,0,0⟩ := iPow_zero_num n
    simp only [show (swapJ zeroJ).2 = (swapJ zeroJ).1 from rfl,h]
  · unfold combine
    have h (n : ZMod 4) : iPow n (APFPaper6.MarkWorld.relay (swapJ zeroJ).1) = ⟨0,0,0,0⟩ := iPow_zero_num n
    simp only [show (swapJ zeroJ).2 = (swapJ zeroJ).1 from rfl,h]
  · rw [Native142.zeroCombine,Native142.zeroCombine]

private theorem same (L M : LinksQ) (matchLink : ∀ i p, near i p = true → L i p = M i p)
    (n : Nat) (p : V3) (bound : inside n p = true) : value L n p = value M n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    obtain ⟨⟨⟨hb,ha⟩,bl⟩,al⟩ := Bool.and_eq_true_iff.mp bound |>.imp_left (fun e => Bool.and_eq_true_iff.mp e |>.imp_left Bool.and_eq_true_iff.mp)
    simp only [value,next,ih _ hb,ih _ ha]
    apply combineAgree
    · rcases Bool.or_eq_true_iff.mp bl with e | e
      · exact Or.inr (dark M _ _ (by simpa using e))
      · exact Or.inl (matchLink _ _ e)
    · rcases Bool.or_eq_true_iff.mp al with e | e
      · exact Or.inr (dark M _ _ (by simpa using e))
      · exact Or.inl (congrArg Neg.neg (matchLink _ _ e))

/-- Native eleven-tick target depends on planar counts only on this small rectangle.
There is no restriction on the field pattern outside it. -/
theorem «local» (A B : PlanarTrial142.Flux)
    (box : ∀ x y : ℤ, -1 ≤ x → x ≤ 1 → 1 ≤ y → y ≤ 4 → A x y = B x y) :
    value (Patterns139.links A) 11 ⟨1,4,0⟩ = value (Patterns139.links B) 11 ⟨1,4,0⟩ := by
  apply same
  · intro i p h
    rcases p with ⟨x,y,z⟩
    by_cases axis : i = 1
    · subst i
      obtain ⟨lo,hi,yl,yh⟩ : -1 ≤ x ∧ x ≤ 2 ∧ 1 ≤ y ∧ y ≤ 4 := by simpa [near] using h
      have neg := box (-1) y (by decide) (by decide) yl yh
      have nil := box 0 y (by decide) (by decide) yl yh
      have pos := box 1 y (by decide) (by decide) yl yh
      have atMinus (f : ℤ → ZMod 4) : Patterns139.primitive f (-1) = -f (-1) := by
        change -(∑ j ∈ Finset.range 1, f (.negSucc j)) = -f (.negSucc 0)
        simp
      interval_cases x
      · change Patterns139.primitive (fun u => A u y) (-1) = Patterns139.primitive (fun u => B u y) (-1)
        rw [atMinus,atMinus,neg]
      all_goals simp [Patterns139.links,Patterns139.primitive,Finset.sum_range_succ,nil,pos]
    · simp [Patterns139.links,axis]
  · decide +kernel

end Seeker.Locality143

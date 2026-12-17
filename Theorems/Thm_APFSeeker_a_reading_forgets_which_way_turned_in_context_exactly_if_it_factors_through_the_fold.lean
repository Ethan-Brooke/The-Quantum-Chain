/-
APF Foundation Ledger — private research, Seeker 231A
name: APFSeeker_a_reading_forgets_which_way_turned_in_context_exactly_if_it_factors_through_the_fold
title: A reading of all four corners factors through the fold exactly when replacing the knocked summand never changes it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 565 and 566, rows 556 and 557, Seeker 231.
statement: A reading of all four corners factors through the fold exactly when replacing the knocked summand never changes it.
note: Private research. Supplied receiver where applicable. No general selection of the physical reading or count change.
-/
import Definitions.Def_APFSeeker_AdditionAndAMixedReadingOnTheRawFourCornerJoint

set_option autoImplicit false

namespace Seeker.Mixed231

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFOccupant.RankFour

theorem atBlock (x : Joint) :
    join (background x) (knockA (increment x)) = x ∧
    join (background x) (knockB (increment x)) = sec (fold x) := by
  constructor <;> ext <;> simp [join,background,increment,knockA,knockB,sec,fold]
  ring

theorem normalize (x : Raw4) :
    sum4 (blocks background x) (knockFirst (blocks increment x)) = x ∧
    sum4 (blocks background x) (knockSecond (blocks increment x)) = section4 (fold4 x) := by
  cases x with
  | mk a b c d =>
    constructor
    · simp only [blocks,sum4,knockFirst,(atBlock a).1,(atBlock b).1,(atBlock c).1,(atBlock d).1]
    · simp only [blocks,sum4,knockSecond,(atBlock a).2,(atBlock b).2,(atBlock c).2,(atBlock d).2]
      rfl

theorem foldedSwap (x y : Raw4) :
    fold4 (sum4 x (knockFirst y)) = fold4 (sum4 x (knockSecond y)) := by
  have add (a b : Joint) : fold (join a b) = fold a + fold b := by
    ext <;> simp [fold,join] <;> ring
  simp only [fold4,sum4,knockFirst,knockSecond,add,fold_knockA,fold_knockB]

theorem factorIff {T : Type*} (R : Raw4 → T) :
    stableInContext R ↔ ∀ x y, fold4 x = fold4 y → R x = R y := by
  constructor
  · intro h x y eq
    have secEq (t : Raw4) : R t = R (section4 (fold4 t)) := by
      have e := h (blocks background t) (blocks increment t)
      rwa [(normalize t).1,(normalize t).2] at e
    exact (secEq x).trans ((congrArg (fun j => R (section4 j)) eq).trans (secEq y).symm)
  · intro h x y
    exact h _ _ (foldedSwap x y)

theorem factorMap {T : Type*} (R : Raw4 → T) :
    stableInContext R ↔ ∃! f : Joint2 → T, ∀ x, R x = f (fold4 x) := by
  constructor
  · intro h
    refine ⟨fun j => R (section4 j),?_,?_⟩
    · intro x
      exact (factorIff R).mp h _ _ (the_fold_has_a_section_with_no_division _).symm
    · intro g hg
      funext j
      exact (congrArg g (the_fold_has_a_section_with_no_division j)).symm.trans
        (hg (section4 j)).symm
  · rintro ⟨f,hf,_⟩
    exact (factorIff R).mpr (fun x y e => (hf x).trans ((congrArg f e).trans (hf y).symm))

theorem samePairs {T : Type*} (R : Raw4 → T) (h : stableInContext R)
    (a b c d : Num4) (eq : pairOf a b = pairOf c d) :
    R (raw4 a b) = R (raw4 c d) := by
  apply (factorIff R).mp h
  rwa [the_fold_of_the_raw_pair_is_the_paper_6_pair,the_fold_of_the_raw_pair_is_the_paper_6_pair]

theorem mixedAdditive {T : Type*} [Add T] (R : Raw4 → T)
    (add : ∀ x y, R (sum4 x y) = R x + R y)
    (agree : ∀ x, R (knockFirst x) = R (knockSecond x)) :
    stableInContext R := by
  intro x y
  rw [add,add,agree]

theorem sameHand (R : Raw4 → GaussianInt)
    (add : ∀ x y, R (sum4 x y) = R x + R y)
    (left : ∀ x, R (knockFirst x) = ⟨0,1⟩ * R x)
    (right : ∀ x, R (knockSecond x) = ⟨0,1⟩ * R x) :
    (∃! f : Joint2 → GaussianInt, ∀ x, R x = f (fold4 x)) ∧
    ∀ a b c d, pairOf a b = pairOf c d → R (raw4 a b) = R (raw4 c d) := by
  have h := mixedAdditive R add (fun x => (left x).trans (right x).symm)
  exact ⟨(factorMap R).mp h,samePairs R h⟩

end Seeker.Mixed231

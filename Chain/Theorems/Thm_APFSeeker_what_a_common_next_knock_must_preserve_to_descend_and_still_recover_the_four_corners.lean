/-
APF Foundation Ledger — private research, Seeker 232
name: APFSeeker_what_a_common_next_knock_must_preserve_to_descend_and_still_recover_the_four_corners
title: Blindness before and after a common turn gives descent while ordered recovery needs the output labels
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 568, Auditor 206, Seeker 132, 222 and 231A.
statement: Blindness before and after a common turn gives descent while ordered recovery needs the output labels.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Definitions.Def_APFSeeker_ExchangeOfWholeWaysAndTheirFourOutputs

set_option autoImplicit false

namespace Seeker.Self232

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFOccupant.RankFour
open Seeker.Mixed231

theorem twiceSwap (x : Raw4) : exchange (exchange x) = x := rfl

theorem cross (x : Raw4) : knockFirst (exchange x) = exchange (knockSecond x) := rfl

theorem exchangePair (x y : Num4) : exchange (raw4 x y) = raw4 y x := by
  have rev (a b : GaussianInt) : flipBlock (rawOf a b) = rawOf b a := by
    ext <;> simp [flipBlock,rawOf,mul_comm]
  simp only [exchange,raw4,rev]

theorem foldExchange : respectsSwap fold4 transposeOut := by
  have rev (a : Joint) : fold (flipBlock a) = fold a := by
    ext <;> simp [fold,flipBlock,add_comm]
  intro x
  unfold exchange fold4
  simp only [rev]
  rfl

theorem transposeQuarter (x : Joint2) :
    transposeOut (jquarter x) = jquarter (transposeOut x) := rfl

/-- Test only the realized outputs. No involution or cancellation off that image. -/
theorem naturalIff {T : Type*} (R : Raw4 → T) (swap turn : T → T)
    (e : respectsSwap R swap) (h : ∀ x, R (knockFirst x) = turn (R x)) :
    (∀ x, R (knockFirst x) = R (knockSecond x)) ↔
    (∀ x, turn (swap (R x)) = swap (turn (R x))) := by
  have eq (x) : turn (swap (R x)) = swap (R (knockSecond x)) := by
    rw [← e x, ← h, cross, e]
  constructor
  · intro a x
    rw [eq,← a x,h]
  · intro a x
    have q := a (exchange x)
    rw [e,← e x,← e (exchange x),twiceSwap,← h,← h, cross, ← e,twiceSwap] at q
    exact q

/-- No hand law required. Today and after the same address are separate observations. -/
theorem nextIff {T : Type*} (R : Raw4 → T) (e : respectsSwap R id) :
    (∀ x, R (knockFirst (exchange x)) = R (knockFirst x)) ↔
      (∀ x, R (knockFirst x) = R (knockSecond x)) := by
  have eq (x) : R (knockFirst (exchange x)) = R (knockSecond x) := by
    rw [cross]; exact e _
  simp only [eq]
  exact ⟨fun h x => (h x).symm,fun h x => (h x).symm⟩

theorem wholeIff {T : Type*} [Add T] (R : Raw4 → T) (swap turn : T → T)
    (e : respectsSwap R swap) (h : ∀ x, R (knockFirst x) = turn (R x))
    (add : ∀ x y, R (sum4 x y) = R x + R y) :
    (∃! f : Joint2 → T, ∀ x, R x = f (fold4 x)) ↔
      ∀ x, turn (swap (R x)) = swap (turn (R x)) := by
  rw [← naturalIff R swap turn e h]
  constructor
  · rintro ⟨f,hf,_⟩ x
    obtain ⟨a,b⟩ := both_ways_knocks_fold_to_the_joints_quarter_turn x
    rw [hf,hf,a,b]
  · exact fun a => (factorMap R).mp (mixedAdditive R add a)

/-- A blind answer that recovers all ordered corners can only do so on fixed outputs
when both presentations are present. -/
theorem recoveryBoundary {T : Type*} (R : Raw4 → T) (e : respectsSwap R id)
    (read : T → Joint2) (x : Raw4)
    (a : read (R x) = fold4 x) (b : read (R (exchange x)) = fold4 (exchange x)) :
    transposeOut (fold4 x) = fold4 x := by
  rw [← foldExchange,← b,e]
  exact a

theorem trueSelf (x : Num4) : transposeOut (pairOf x x) = pairOf x x := by
  rw [← the_fold_of_the_raw_pair_is_the_paper_6_pair,← foldExchange,exchangePair]

theorem noOrderedRecovery {T : Type*} (R : Raw4 → T) (e : respectsSwap R id) :
    ¬ ∃ read : T → Joint2, ∀ a b, read (R (raw4 a b)) = pairOf a b := by
  rintro ⟨read,h⟩
  let a : Num4 := ⟨1,0,0,0⟩
  let b : Num4 := ⟨0,0,1,0⟩
  have t := e (raw4 a b)
  rw [exchangePair] at t
  have q : pairOf b a = pairOf a b :=
    (h b a).symm.trans ((congrArg read t).trans (h a b))
  have u := congrArg (fun p : Joint2 => p.1.y) q
  change (0 : ℤ) = 1 at u
  exact zero_ne_one u

end Seeker.Self232

/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_checked_statements_for_signed_receiver_tests
title: Checked in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Checked161.lean and its original source and build records.
statement: The positive late address by itself cannot classify agreement when the first turn varies. Both exhibited words are admitted on their original launches.
-/
import Theorems.Thm_APFSeeker_the_serial_statements_for_signed_receiver_tests
import Theorems.Thm_APFSeeker_the_late_statements_for_signed_receiver_tests
import Theorems.Thm_APFSeeker_the_late_ledger_statements_for_signed_receiver_tests
import Theorems.Thm_APFSeeker_the_blank_statements_for_signed_receiver_tests

set_option autoImplicit false

namespace Seeker.Checked161

open APFOne APFOne.Quarter APFPaper6.TurnRule3 APFPaper1.Continuation

open Seeker.Serial161 (Record between)

open Seeker.Word161 (active key terminal)

open Seeker.Ledger161 (whole)

open Seeker.Patterns139 (links)

private theorem signNonzero (b : Bool) : Patch161.sign b ≠ 0 := by cases b <;> decide

private theorem earlyOpen (ref target : Bool) :
    Rect616.vertical (Patch161.link ref target) 2 0 0 ≠ 0 ∧
    Rect616.vertical (Patch161.link ref target) 4 (-4) 0 ≠ 0 := by
  obtain ⟨a,_,c⟩ := Patch161.values ref target
  rw [a,c]
  exact ⟨by decide,signNonzero target⟩

/-- The common receiver at twelve ticks labels the comparison of the two
specified signs in its own row for every choice on this patch. -/
theorem early (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (ref target offer : Bool) :
    Record C hr (Patch161.pattern ref target) b k 10 (Ledger161.port offer)
      (offer = (ref ^^ target)) := by
  obtain ⟨a,c⟩ := earlyOpen ref target
  apply Serial161.bind C hc hr _ b k 10 _ _ a c (Ledger161.fresh offer)
  apply Serial161.guardAt _ k 10 _ _ a c
  have order : ([2,0] ++ Clock161.axes 10) = Basis161.axes := by decide
  have dst : Ledger161.port offer = Basis161.dst offer := by cases offer <;> rfl
  rw [order,dst]
  exact Patch161.guard ref target offer

private theorem lateOpen (first middle target : Bool) :
    Rect616.vertical (Late161.link first middle target) 2 0 0 ≠ 0 ∧
    Rect616.vertical (Late161.link first middle target) 4 (-4) 0 ≠ 0 := by
  obtain ⟨a,_,c⟩ := Late161.values first middle target
  rw [a,c]
  exact ⟨signNonzero first,signNonzero target⟩

/-- One further tick gives target-specific positive offers on all eight
backgrounds. The first and intervening assigned signs are independent. -/
theorem late (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (first middle target offer : Bool) :
    Record C hr (Late161.pattern first middle target) b k 11 (LateLedger161.port offer)
      (offer = target) := by
  obtain ⟨a,c⟩ := lateOpen first middle target
  apply Serial161.bind C hc hr _ b k 11 _ _ a c (LateLedger161.fresh offer)
  apply Serial161.guardAt _ k 11 _ _ a c
  have order : ([2,0] ++ Clock161.axes 11) = Late161.axes := by decide
  have dst : LateLedger161.port offer = Late161.dst offer := by cases offer <;> rfl
  rw [order,dst]
  exact Late161.guard first middle target offer

/-- On a matching successful offer the original two entries and the new
answer are present together in the actual reached, admitted finish. -/
theorem positive {C : NNReal} {hr : Respects C} {A : ℤ → ℤ → ZMod 4}
    {b : Bool} {k : Fin 2} {n : Nat} {p : V3} {answer : Prop}
    (r : Record C hr A b k n p answer) (a : answer) (capacity : 8 ≤ cap C gTwo) :
    let x := Observation160.launch A b
    let z := terminal n p false (between A k)
    InClassQO C gTwo x ⟨gTwo,whole k n p false⟩ ∧
    Executes stepQO (whole k n p false) x z ∧
    Return.satisfies C hr (z.1.1,z.2) ∧
    z.1.1.1 Receiver148.detectorKey = true ∧
    z.1.1.1 (Word160.detectorKey .across) = true ∧ z.1.1.1 (key n p false) = true := by
  intro x z
  obtain ⟨_,_,_,_,_,run,_,_,admitted,kept⟩ := r
  obtain ⟨task,one,two,posted,_⟩ := kept a
  exact ⟨admitted.mpr ⟨a,capacity⟩,(run _).mpr ⟨a,rfl⟩,task,one,two,posted⟩

/-- Changing only the intervening turn flips the successful early offer at
fixed old sums, with both whole histories separately admitted from their launches. -/
theorem middleChangesWinner (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (capacity : 8 ≤ cap C gTwo) (b : Bool) (k : Fin 2) (middle offer : Bool) :
    let A := Patch161.pattern middle false
    Rect616.vertical (links A) 2 0 0 = 1 ∧ Rect616.vertical (links A) 4 (-4) 0 = 1 ∧
    (InClassQO C gTwo (Observation160.launch A b) ⟨gTwo,whole k 10 (Ledger161.port offer) false⟩ ↔
      offer = middle) := by
  intro A
  obtain ⟨a,_,d⟩ := Patch161.values middle false
  obtain ⟨_,_,_,_,_,_,_,_,admitted,_⟩ := early C hc hr b k middle false offer
  refine ⟨a,d,admitted.trans ?_⟩
  cases middle <;> simpa only [Bool.xor_false] using
    (and_iff_left capacity : (offer = _ ∧ 8 ≤ cap C gTwo) ↔ offer = _)

/-- A known first sign can be compared with the recorded target at the late
port. Both equivalent paid admissions are complete original histories. -/
theorem knownFirst (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (capacity : 8 ≤ cap C gTwo) (b : Bool) (k : Fin 2) (first middle target : Bool) :
    let A := Late161.pattern first middle target
    InClassQO C gTwo (Observation160.launch A b) ⟨gTwo,whole k 11 (LateLedger161.port first) false⟩ ↔
      Rect616.vertical (links A) 2 0 0 = Rect616.vertical (links A) 4 (-4) 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,admitted,_⟩ := late C hc hr b k first middle target first
  exact admitted.trans ((and_iff_left capacity).trans (Late161.equalityIff first middle target).symm)

/-- The positive late address by itself cannot classify agreement when the
first turn varies. Both exhibited words are admitted on their original launches. -/
theorem noLateEqualityOfWinningPort (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (capacity : 8 ≤ cap C gTwo) (b : Bool) (k : Fin 2) :
    ¬ ∃ decoder : Bool → Prop, ∀ first middle target offer : Bool,
      InClassQO C gTwo (Observation160.launch (Late161.pattern first middle target) b)
        ⟨gTwo,whole k 11 (LateLedger161.port offer) false⟩ →
      (decoder offer ↔ Rect616.vertical (Late161.link first middle target) 2 0 0 =
        Rect616.vertical (Late161.link first middle target) 4 (-4) 0) := by
  rintro ⟨decoder,reads⟩
  have admitted (first : Bool) :=
    (positive (late C hc hr b k first false false false) rfl capacity).1
  have yes := (reads false false false false (admitted false)).mpr
    ((Late161.equalityIff false false false).mpr rfl)
  have neq := (Late161.equalityIff true false false).mp
    ((reads true false false false (admitted true)).mp yes)
  exact Bool.noConfusion neq

end Seeker.Checked161

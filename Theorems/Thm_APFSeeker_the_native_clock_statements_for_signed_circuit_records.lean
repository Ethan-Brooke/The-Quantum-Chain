/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_the_native_clock_statements_for_signed_circuit_records
title: Native clock in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, NativeClock140.lean and its original source and build records.
statement: One original trial, one ring, actual second and fourth cuts and the full resource union at each cut. The two-sample reading indexes execution history.
-/
import Definitions.Def_APFSeeker_TheNativeClockForSignedCircuitRecords

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOriented

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open APFPaper5.K1.SideAndRing (held)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Pair083 (named83)

open Seeker.Knock132 (after nativeWord)

open APFPaper5.K2.Record145

namespace Seeker.NativeClock140

theorem physicalWay (s : Room) (k : Fin 2) (h : held (context89 s.2 k)) :
    way (after k s) k = APFPaper5.K2.RunOfKnocks.knock (way s k) := by
  have a := TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ h
  have u : context89 (after k s).2 k = APFPaper5.K1.SideAndRing.knock (context89 s.2 k) := by
    change context89 (Knock132.afterMem k s.2) k = _
    rw [Knock132.contextAction]
    simp [APFOccupant.RingWords.knockAtCtx]
  simpa only [way, u, APFPaper5.K2.RunOfKnocks.knock, Prod.mk.injEq] using a.2

private theorem ownAfter (k : Fin 2) (s : Room) : (after k s).2.1 = s.2.1 := by
  have h := APFSib.OriginalReEntry.each_knock_keeps_the_own_cells s.2
  fin_cases k
  · exact h.1
  · exact h.2

theorem paidCuts (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) (n : Nat) :
    let x := start site b named83
    let s := afterService89 named83
    physical C hr x s k n ∧ InClass C gTwo x ⟨gTwo,history k n⟩ ∧
    (∀ ε, Price086.bill86 ε (history k n) = 3 * ε) ∧
    ∀ {t : Ctx} (v : Word Fr gTwo t), InClass C gTwo x ⟨t,(history k n).append v⟩ ↔
      (∃ y, Executes step v (cut k s n) y) ∧ calibration gTwo (keys ∪ charge v) ≤ cap C gTwo := by
  intro x s
  have orig := Knock132.named C hc hr b k
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,startRun,task,hs,_,_,_,_,_,_,_,wholeAd,_,_,baseCost,_,_⟩ := orig
  have paid := (SharedSuffix138.barePrefix C hc hr b).2.1
  have fit := wholeAd.2
  change calibration gTwo (charge (Knock132.wholeWord k)) ≤ cap C gTwo at fit
  rw [baseCost] at fit
  have actual : physical C hr x s k n := by
    induction n with
    | zero => exact ⟨startRun,paid,task,hs,rfl⟩
    | succ n ih =>
      obtain ⟨r,hp,met,hheld,own⟩ := ih
      have owns : ∀ j, LawsOfForm.value ((cut k s n).2.1 j) = true := by
        rw [own]
        exact Knock132.ownAtSettlement named83
      exact ⟨(executes_append step _ _ _ _).2 ⟨_,r,Knock132.nativeRuns k _⟩,
        (charge_append _ _).trans (by rw [hp, Finset.union_eq_left.mpr (Knock132.nativeCost k)]),
        Knock132.keepTask C hr k _ owns met, Knock132.heldAfter k _ hheld,
        (ownAfter k _).trans own⟩
  refine ⟨actual,⟨⟨_,actual.1⟩,?_⟩,?_,?_⟩
  · change calibration gTwo (charge (history k n)) ≤ _
    rwa [actual.2.1]
  · intro ε
    change ε * calibration gTwo (charge (history k n)) = 3 * ε
    rw [actual.2.1, ServingMotion.exact_bill site, mul_comm]
  · intro t v
    rw [Close124.fitsAfter C _ actual.1, actual.2.1]

private theorem agreeReduced (x : Bool × Bool) :
    omult rev (once x + once x) = omult rev (opposedRest x) := by
  rcases x with ⟨a,b⟩; funext y; rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem differRaw (x : Bool × Bool) : once x + once x ≠ opposedRest x := by
  intro eq
  have bad := congrFun eq x
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> revert bad <;> decide

theorem sameClock (s : Room) (k : Fin 2) (hs : ∀ j, held (context89 s.2 j)) :
    observed s k 2 = restMoments (way s k) ∧
    observed s k 4 = once (way s k) + once (way s k) ∧
    omult rev (observed s k 4) = omult rev (opposedRest (way s k)) ∧
    observed s k 4 ≠ opposedRest (way s k) := by
  have h1 := Knock132.heldAfter k s.2 hs
  have h2 := Knock132.heldAfter k (after k s).2 h1
  have h3 := Knock132.heldAfter k (after k (after k s)).2 h2
  have q0 := physicalWay s k (hs k)
  have q1 := physicalWay (after k s) k (h1 k)
  have q2 := physicalWay (after k (after k s)) k (h2 k)
  have q3 := physicalWay (after k (after k (after k s))) k (h3 k)
  have q4 (x : Bool × Bool) : let q := APFPaper5.K2.RunOfKnocks.knock; q (q (q (q x))) = x := by
    rcases x with ⟨a,b⟩; cases a <;> cases b <;> rfl
  simp only [observed, cut, q3,q2,q1,q0,q4,restMoments]
  exact ⟨trivial,trivial,agreeReduced _,differRaw _⟩

/-- On the original interpretation "the current ring supplies its two rest
moments", no reached room, even after an arbitrary executed word, can supply
the literal opposed drawing. The two-sample construction uses history. -/
theorem noCurrentRest (s : Room) (k : Fin 2) (x : Bool × Bool) :
    restMoments (way s k) ≠ opposedRest x :=
  Anchor139.noCarryWord (way s k) x []

/-- One original trial, one ring, actual second and fourth cuts and the full
resource union at each cut. The two-sample reading indexes execution history. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    let x := start site b named83
    let s := afterService89 named83
    HeldGrid138.OriginalRun C hr b k ∧
    (∀ n, physical C hr x s k n ∧ InClass C gTwo x ⟨gTwo,history k n⟩ ∧
      (∀ ε, Price086.bill86 ε (history k n) = 3 * ε) ∧
      ∀ {t : Ctx} (v : Word Fr gTwo t), InClass C gTwo x ⟨t,(history k n).append v⟩ ↔
        (∃ y, Executes step v (cut k s n) y) ∧ calibration gTwo (keys ∪ charge v) ≤ cap C gTwo) ∧
    observed s k 2 = restMoments (way s k) ∧
    observed s k 4 = once (way s k) + once (way s k) ∧
    omult rev (observed s k 4) = omult rev (opposedRest (way s k)) ∧
    observed s k 4 ≠ opposedRest (way s k) := by
  intro x s
  exact ⟨(HeldGrid138.named C hc hr b k).1,paidCuts C hc hr b k,
    sameClock s k (paidCuts C hc hr b k 0).1.2.2.2.1⟩

end Seeker.NativeClock140

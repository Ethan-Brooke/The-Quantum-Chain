/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_the_retained_clock_statements_for_signed_circuit_records
title: Retained clock in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, RetainedClock140.lean and its original source and build records.
statement: Establishes retained clock results for signed circuit records, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheRetainedClockForSignedCircuitRecords

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOriented

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open APFMark.Inside (twoModulators Wire runWire)

open APFPaper5.K1.SideAndRing (held)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Pair083 (named83)

open Seeker.Knock132 (after nativeWord)

open APFPaper5.K2.Record145 Seeker.NativeClock140

namespace Seeker.RetainedClock140

theorem captured (s : Room) :
    Executes step capture s (copy s) ∧ (copy s).2.1 = s.2.1 ∧
    (∀ k, context89 (copy s).2 k = context89 s.2 0) ∧ charge capture ⊆ keys := by
  refine ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,?_,?_,?_⟩
  · funext i; fin_cases i <;> rfl
  · intro k
    fin_cases k <;> apply Prod.ext <;> first | rfl | (funext j; fin_cases j <;> rfl)
  · change _ ∪ ∅ ⊆ keys
    simpa only [Finset.union_empty] using Dispatch.wireCost latch

private theorem taskAfterCopy (C : NNReal) (hr : Respects C) (s : Room)
    (own : ∀ i, LawsOfForm.value (s.2.1 i) = true)
    (previous : Return.satisfies C hr s) : Return.satisfies C hr (copy s) := by
  intro t ht
  have ok := previous t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val s = true at ok
  change d.val (copy s) = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d; exact ok
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    change APFMark.Inside.sideAt twoModulators.dims twoModulators.content i (copy s).2 = true
    have o : LawsOfForm.value ((copy s).2.1 i) = true := by rw [(captured s).2.1]; exact own i
    simp [APFMark.Inside.sideAt,o]

theorem remembered (s : Room) (n : Nat) : context89 (room s n).2 1 = context89 s.2 0 := by
  induction n with
  | zero => exact (captured s).2.2.1 1
  | succ n h =>
    change context89 (Knock132.afterMem 0 (room s n).2) 1 = _
    rw [Knock132.contextAction]
    simpa [APFOccupant.RingWords.knockAtCtx] using h

theorem roomReading (s : Room) (n : Nat) : reading (room s n) = observed (copy s) 0 n := by
  have eq : context89 (room s n).2 1 = context89 (copy s).2 0 :=
    (remembered s n).trans ((captured s).2.2.1 0).symm
  change once ((context89 (room s n).2 1).2 3,(context89 (room s n).2 1).2 7) + _ =
    once ((context89 (copy s).2 0).2 3,(context89 (copy s).2 0).2 7) + _
  rw [eq]
  rfl

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    let s := afterService89 named83
    HeldGrid138.OriginalRun C hr b 0 ∧
    (∀ n, Executes step (history n) x (room s n) ∧ InClass C gTwo x ⟨gTwo,history n⟩ ∧
      Return.satisfies C hr (room s n) ∧ charge (history n) = keys ∧
      (∀ ε, Price086.bill86 ε (history n) = 3 * ε) ∧
      ∀ {t : Ctx} (v : Word Fr gTwo t), InClass C gTwo x ⟨t,(history n).append v⟩ ↔
        (∃ y, Executes step v (room s n) y) ∧ calibration gTwo (keys ∪ charge v) ≤ cap C gTwo) ∧
    (∀ n, context89 (room s n).2 1 = context89 s.2 0) ∧
    reading (room s 2) = restMoments (way s 0) ∧
    omult rev (reading (room s 4)) = omult rev (opposedRest (way s 0)) ∧
    reading (room s 4) ≠ opposedRest (way s 0) := by
  intro x s
  obtain ⟨r,p,t,h,_⟩ := (paidCuts C hc hr b 0 0).1
  change charge serveThenSettle89 = keys at p
  have own := Knock132.ownAtSettlement named83
  have hh (j) : held (context89 (copy s).2 j) := by rw [(captured s).2.2.1 j]; exact h 0
  have cuts (n : Nat) : Cuts C hr x s n := by
    induction n with
    | zero =>
      exact ⟨(executes_append step _ _ _ _).2 ⟨s,r,(captured s).1⟩,
        (charge_append _ _).trans (by rw [p, Finset.union_eq_left.mpr (captured s).2.2.2]),
        taskAfterCopy C hr s own t,hh,(captured s).2.1⟩
    | succ n ih =>
      obtain ⟨ran,paid,met,hs,os⟩ := ih
      have stay : (after 0 (room s n)).2.1 = (room s n).2.1 :=
        (APFSib.OriginalReEntry.each_knock_keeps_the_own_cells (room s n).2).1
      have q : ∀ i, LawsOfForm.value ((room s n).2.1 i) = true := by rw [os]; exact own
      exact ⟨(executes_append step _ _ _ _).2 ⟨_,ran,Knock132.nativeRuns 0 _⟩,
        (charge_append _ _).trans (by rw [paid, Finset.union_eq_left.mpr (Knock132.nativeCost 0)]),
        Knock132.keepTask C hr 0 _ q met,Knock132.heldAfter 0 _ hs,stay.trans os⟩
  have clock := sameClock (copy s) 0 hh
  have w : way (copy s) 0 = way s 0 := by simp [way,(captured s).2.2.1]
  rw [w] at clock
  refine ⟨(HeldGrid138.named C hc hr b 0).1,?_,remembered s,
    (roomReading s 2).trans clock.1, ?_, ?_⟩
  · intro n
    obtain ⟨ran,paid,task,_,_⟩ := cuts n
    refine ⟨ran,⟨⟨_,ran⟩,?_⟩,task,paid,?_,?_⟩
    · change calibration gTwo (charge (history n)) ≤ _
      rw [paid]; exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
    · exact Service097.priced97 _ paid
    · intro ctx v; rw [Close124.fitsAfter C _ ran,paid]
  · rw [roomReading]; exact clock.2.2.1
  · rw [roomReading]; exact clock.2.2.2

end Seeker.RetainedClock140

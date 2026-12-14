/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_the_clock_test_statements_for_signed_circuit_records
title: Clock test in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, ClockTest140.lean and its original source and build records.
statement: The same fixed comparison word rejects at the opposed physical endpoint, and executes at the equal endpoint with a drawn retained result, both ring contexts preserved, the original carried task and a whole three-key bill.
-/
import Definitions.Def_APFSeeker_TheClockTestForSignedCircuitRecords

set_option autoImplicit false

open APFPaper1.Continuation APFOne LawsOfForm

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open APFMark.Inside (twoModulators Wire runWire drawCell)

open APFPaper5.K1.SideAndRing (held)

open Seeker.Domain089 (context89 afterService89)

open Seeker.Dispatch (Room keys)

open Seeker.Pair083 (named83 reached83)

open Seeker.NativeClock140 (way cut physicalWay)

open Seeker.RetainedClock140 (room copy history)

namespace Seeker.ClockTest140

theorem guard (s : Room) (i : Fin 2) :
    value ((mark s).2.1 i) = true ↔ (way s 0).1 = (way s 1).1 := by
  change ((!((!value (s.2.2 4)) || (!value (s.2.2 13)))) ||
    (!( (!!value (s.2.2 4)) || (!!value (s.2.2 13))))) = true ↔
    value (s.2.2 4) = value (s.2.2 13)
  cases value (s.2.2 4) <;> cases value (s.2.2 13) <;> decide

theorem testRuns (s z : Room) :
    Executes step test s z ↔ (way s 0).1 = (way s 1).1 ∧ z = mark s := by
  constructor
  · rintro ⟨a,⟨_,rfl⟩,b,⟨h,rfl⟩,e⟩
    exact ⟨(guard s 0).mp h,Eq.symm e⟩
  · rintro ⟨agree,rfl⟩
    exact ⟨mark s,⟨trivial,rfl⟩,mark s,⟨(guard s 0).mpr agree,rfl⟩,rfl⟩

theorem testCost : charge test ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators compareWire)) ∪
    ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
  intro a ha
  rcases Finset.mem_union.mp ha with hw | he
  · exact Dispatch.wireCost compareWire hw
  · rcases Finset.mem_union.mp he with h | h
    · obtain ⟨i,hi,_⟩ := Finset.mem_map.mp h
      exact (Finset.notMem_empty i hi).elim
    · exact (Finset.notMem_empty a h).elim

/-- The successful comparison retains the full task and both ring readings. -/
theorem afterTest (C : NNReal) (hr : Respects C) (s : Room) (met : Return.satisfies C hr s)
    (agree : (way s 0).1 = (way s 1).1) :
    Return.satisfies C hr (mark s) ∧ ∀ j, context89 (mark s).2 j = context89 s.2 j := by
  constructor
  · intro t ht
    have ok := met t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
    change d.val s = true at ok
    change d.val (mark s) = true
    rcases Finset.mem_insert.mp hd with eq | inside
    · subst d; exact ok
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
      change APFMark.Inside.sideAt twoModulators.dims twoModulators.content i (mark s).2 = true
      simp [APFMark.Inside.sideAt,(guard s i).mpr agree]
  · intro j; fin_cases j <;> apply Prod.ext <;> first | rfl | (funext i; fin_cases i <;> rfl)

private theorem agreeAt (s : Room) (hs : ∀ j, held (context89 s.2 j)) :
    (way (room s 2) 0).1 ≠ (way (room s 2) 1).1 ∧
    (way (room s 4) 0).1 = (way (room s 4) 1).1 := by
  let u := copy s
  have hh (j) : held (context89 u.2 j) := by change held (context89 (copy s).2 j); rw [(RetainedClock140.captured s).2.2.1 j]; exact hs 0
  have h1 := Knock132.heldAfter 0 u.2 hh
  have h2 := Knock132.heldAfter 0 (Knock132.after 0 u).2 h1
  have h3 := Knock132.heldAfter 0 (Knock132.after 0 (Knock132.after 0 u)).2 h2
  have q0 := physicalWay u 0 (hh 0)
  have q1 := physicalWay (Knock132.after 0 u) 0 (h1 0)
  have q2 := physicalWay (Knock132.after 0 (Knock132.after 0 u)) 0 (h2 0)
  have q3 := physicalWay (Knock132.after 0 (Knock132.after 0 (Knock132.after 0 u))) 0 (h3 0)
  have ref (n : Nat) : way (room s n) 1 = way u 0 := by
    have r := (RetainedClock140.remembered s n).trans ((RetainedClock140.captured s).2.2.1 0).symm
    change ((context89 (room s n).2 1).2 3,(context89 (room s n).2 1).2 7) = _
    rw [r]; rfl
  rw [ref 2, ref 4]
  change (way (cut 0 u 2) 0).1 ≠ _ ∧ (way (cut 0 u 4) 0).1 = _
  simp only [cut,q3,q2,q1,q0,APFPaper5.K2.RunOfKnocks.knock,Bool.not_not]
  cases (way u 0).1 <;> decide

/-- The same fixed comparison word rejects at the opposed physical endpoint,
and executes at the equal endpoint with a drawn retained result, both ring
contexts preserved, the original carried task and a whole three-key bill. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    let s := afterService89 named83
    let good := (history 4).append test
    let bad := (history 2).append test
    HeldGrid138.OriginalRun C hr b 0 ∧
    ¬ InClass C gTwo x ⟨gTwo,bad⟩ ∧ charge bad = keys ∧
    Executes step good x (mark (room s 4)) ∧ InClass C gTwo x ⟨gTwo,good⟩ ∧
    (∀ i, value ((mark (room s 4)).2.1 i) = true) ∧
    (∀ j, context89 (mark (room s 4)).2 j = context89 (room s 4).2 j) ∧
    Return.satisfies C hr (mark (room s 4)) ∧ charge good = keys ∧
    (∀ ε, Price086.bill86 ε good = 3*ε) ∧
    ∀ {t : Ctx} (v : Word Fr gTwo t), InClass C gTwo x ⟨t,good.append v⟩ ↔
      (∃ y, Executes step v (mark (room s 4)) y) ∧ calibration gTwo (keys ∪ charge v) ≤ cap C gTwo := by
  intro x s good bad
  have a := RetainedClock140.named C hc hr b
  have heldAt0 := (NativeClock140.paidCuts C hc hr b 0 0).1.2.2.2.1
  obtain ⟨badTest,goodTest⟩ := agreeAt s heldAt0
  have h4 := a.2.1 4
  have h2 := a.2.1 2
  have complete := (executes_append step _ _ _ _).2 ⟨_,h4.1,(testRuns _ _).2 ⟨goodTest,rfl⟩⟩
  have chargeAt (n : Nat) : charge ((history n).append test) = keys :=
    (charge_append _ _).trans (by rw [(a.2.1 n).2.2.2.1, Finset.union_eq_left.mpr testCost])
  have paid := chargeAt 4
  have afterOk := afterTest C hr _ h4.2.2.1 goodTest
  refine ⟨a.1,?_,chargeAt 2,complete,⟨⟨_,complete⟩,?_⟩,fun i => (guard _ i).mpr goodTest,
    afterOk.2,afterOk.1,paid,Service097.priced97 _ paid,?_⟩
  · rintro ⟨⟨z,ran⟩,_⟩
    obtain ⟨u,early,tail⟩ := (executes_append step _ _ _ _).1 ran
    have e := (reached83 _ early).symm.trans (reached83 _ h2.1)
    subst u; exact badTest ((testRuns _ _).1 tail).1
  · change calibration gTwo (charge good) ≤ _
    rw [paid]; exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · intro t v; rw [Close124.fitsAfter C good complete,paid]

end Seeker.ClockTest140

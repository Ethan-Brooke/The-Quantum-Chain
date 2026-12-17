/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_one_counted_ring_turn_after_each_flight_keeps_the_original_grid_and_the_entire_budget
title: One actual held-ring knock after every flight preserves the traveling grid and every original task at three addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: One actual held-ring knock after every flight preserves the traveling grid and every original task at three addresses. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTimedRingAndTheTwoReadingsOfTheSignedKnock

set_option autoImplicit false

namespace Seeker.Mark216
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

theorem still (n : ℕ) (x : Room) : (reached 0 n x).1 = x.1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem sameGrid (a n : ℕ) : (room a n).1 = (endpoint n).1 := by
  have initial : home.1 = served.1 := by
    have f (l : List (Fin 8)) (x : Room) : (Seeker.Return.settle l x).1 = x.1 := by
      induction l generalizing x with
      | nil => rfl
      | cons j l ih => exact ih (Seeker.Return.update j x)
    exact f _ _
  unfold room endpoint Seeker.Orbit101.room101 startAt
  rw [still,still,initial]

theorem grow (a n : ℕ) :
    room a (n+1) = Knock132.after 0 (move91 (room a n)) := by
  unfold room Seeker.Orbit101.room101
  simp only [Prepare150.reached,Knock132.after]
  rw [Function.iterate_succ_apply']
  rfl

theorem advanceWord (a n : ℕ) :
    Executes step unitWord (room a n) (room a (n+1)) ∧ charge unitWord ⊆ keys := by
  rw [grow]
  constructor
  · exact (executes_append step _ _ _ _).2
      ⟨_,(Seeker.Lineage091.lapRuns91 _ _).1.mpr rfl,Knock132.nativeRuns _ _⟩
  · rw [unitWord,charge_append,(Seeker.Lineage091.lapRuns91 (room a n) (room a n)).2,
        Finset.empty_union]
    exact Knock132.nativeCost _

theorem paid {C : NNReal} {hr : Respects C} {b : Bool} {s z : Room} {w : Word Fr gTwo gTwo}
    (h : Complete C hr b w s) (v : Word Fr gTwo gTwo)
    (e : Executes step v s z) (c : charge v ⊆ keys) (t : Seeker.Return.satisfies C hr z) :
    Complete C hr b (w.append v) z := by
  have k : charge (w.append v) = keys := by rw [charge_append,h.2.2.2.1,Finset.union_eq_left.mpr c]
  have p : Executes step (w.append v) (launch b) z :=
    (executes_append step _ _ _ _).2 ⟨_,h.1,e⟩
  have q := h.2.1.2
  change calibration gTwo (charge w) ≤ cap C gTwo at q
  rw [h.2.2.2.1] at q
  refine ⟨p,⟨⟨_,p⟩,?_⟩,t,k,?_,?_⟩
  · change calibration gTwo (charge (w.append v)) ≤ cap C gTwo
    rwa [k]
  · intro ε
    change ε * calibration gTwo (charge (w.append v)) = 3 * ε
    rw [k,ServingMotion.exact_bill site,mul_comm]
  · intro g u
    rw [Close124.fitsAfter C _ p,k]

theorem basePaid (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    Complete C hr b serveThenSettle89 home ∧
    ∃ a : Fin 4, atPhase 0 (startAt a.val) 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,e,p,k,d,t,_,h⟩ := Domain089.namedFirst89 C hc hr b
  refine ⟨⟨e,p,t,k,d,?_⟩,Prepare150.phaseZero 0 home (h 0)⟩
  intro g u
  rw [Close124.fitsAfter C _ e,k]

theorem kept (a n : ℕ) :
    (room a n).2.1 = home.2.1 := by
  change (reached 0 n (reached 0 a home)).2.1 = _
  rw [Prepare150.own,Prepare150.own]

theorem history (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (a n : ℕ) :
    Complete C hr b (path a n) (room a n) := by
  have h := (basePaid C hc hr b).1
  induction n with
  | zero =>
    change Complete C hr b (serveThenSettle89.append (knocks 0 a)) (Prepare150.reached 0 a home)
    exact paid h (knocks 0 a) (Prepare150.runs 0 home a) (Prepare150.cost 0 a)
      (Prepare150.task C hr 0 a home (Knock132.ownAtSettlement Seeker.Pair083.named83) h.2.2.1)
  | succ n ih =>
    have t : Seeker.Return.satisfies C hr (move91 (room a n)) :=
      preservesTask C hr (x := room a n) rfl rfl ih.2.2.1
    have j := Knock132.keepTask C hr 0 (move91 (room a n))
      (fun i => by
        change LawsOfForm.value ((room a n).2.1 i) = true
        rw [kept]
        exact Knock132.ownAtSettlement Seeker.Pair083.named83 i) t
    rw [← grow] at j
    rw [path]
    exact paid ih unitWord (advanceWord a n).1 (advanceWord a n).2 j

end

end Seeker.Mark216

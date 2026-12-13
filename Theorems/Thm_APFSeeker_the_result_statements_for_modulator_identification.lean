/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_the_result_statements_for_modulator_identification
title: Result in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Result150.lean and its original source and build records.
statement: A positive guard on the complemented port at tick two and a positive guard on that same port after tick four both execute, on a single prepared original trial.
-/
import Definitions.Def_APFSeeker_TheResultForModulatorIdentification

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (history home launch Complete)

open Seeker.Prepare150 (atPhase reached)

open Seeker.Timed150 (j)

namespace Seeker.Result150

theorem appendIdentityRead (C : NNReal) (hr : Respects C) (b : Bool)
    (w v : Trial150.LocalWord) (z : Room) (done : Complete C hr b w z)
    (hv : Executes step v z z) (cheap : charge v ⊆ keys) :
    Complete C hr b (w.append v) z := by
  obtain ⟨run,ad,met,paid,_,_⟩ := done
  have go := (executes_append step w v (launch b) z).2 ⟨z,run,hv⟩
  have total : charge (w.append v) = keys := by rw [charge_append,paid,Finset.union_eq_left.mpr cheap]
  have capOld := ad.2
  change calibration gTwo (charge w) ≤ cap C gTwo at capOld
  refine ⟨go,⟨⟨_,go⟩,?_⟩,met,total,?_,?_⟩
  · change calibration gTwo (charge _) ≤ cap C gTwo
    simpa only [total,paid] using capOld
  · intro ε
    change ε * calibration gTwo (charge _) = 3 * ε
    rw [total,ServingMotion.exact_bill APFOne.TicksBeforePair.site,mul_comm]
  · intro t u
    rw [Close124.fitsAfter C _ go,total]

/-- A positive guard on the complemented port at tick two and a positive guard on that
same port after tick four both execute, on a single prepared original trial. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    HeldGrid138.OriginalRun C hr b k ∧
    ∃ n : Fin 4, let s := reached k n.val home
      atPhase k s 0 ∧
      value ((Split150.mid k s).2.2 (j k 7)) = false ∧
      value ((Knock132.after k s).2.2 (j k 7)) = true ∧
      Complete C hr b (history k n.val (dark k)) (Knock132.after k s) ∧
      Complete C hr b ((history k n.val (dark k)).append (bright k)) (Knock132.after k s) ∧
      (¬ ∃ z, Executes step (history k n.val (bright k)) (launch b) z) ∧
      charge (history k n.val (bright k)) = keys := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,served,_,spent,_,_,_,held⟩ := Domain089.namedFirst89 C hc hr b
  obtain ⟨n,hp⟩ := Prepare150.phaseZero k home (held k)
  let s := reached k n.val home
  have hm := (Timed150.midPorts k s hp).2
  have hf := Timed150.finalPort k s hp
  have inverse : ∀ t, Executes step (dark k) (Split150.mid k s) t ↔ True ∧ t = Split150.mid k s := by
    intro t
    rw [show Executes step (dark k) (Split150.mid k s) t ↔ _ from Scratch150.namedIff k n.val _ false t,hm]
    simp [s]
  have first := Trial150.finish C hc hr b k n.val (dark k) (Tap150.calibratedCost ..) inverse
  refine ⟨(HeldGrid138.named C hc hr b k).1,n,hp,hm,hf,first,?_,?_,
    Trial150.priceKeys k n.val (bright k) spent (Tap150.cost _)⟩
  · exact appendIdentityRead C hr b _ _ _ first
      ((Tap150.runIff _ _ _).2 ⟨hf,rfl⟩) (Tap150.cost _)
  · rintro ⟨z,run⟩
    have yes := ((Trial150.cutIff b k n.val (bright k)
      (value ((Split150.mid k s).2.2 (j k 7)) = true) served
      (Tap150.runIff _ _) z).mp run).1
    simp [hm] at yes

end Seeker.Result150

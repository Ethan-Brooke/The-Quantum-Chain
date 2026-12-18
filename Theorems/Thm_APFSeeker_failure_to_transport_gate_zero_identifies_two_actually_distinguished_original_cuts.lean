/-
APF Foundation Ledger — private research, Seeker 284
name: APFSeeker_failure_to_transport_gate_zero_identifies_two_actually_distinguished_original_cuts
title: A failed first gate match forces loss of the whole paid future distinction against phase two
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193 and 283 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: A failed first gate match forces loss of the whole paid future distinction against phase two. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_receiver_can_read_all_three_starts_under_one_full_budget
import Theorems.Thm_APFSeeker_a_common_reverse_on_the_two_early_pairs_forces_the_first_response

set_option autoImplicit false

namespace Seeker.Response284

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}


theorem costOfFailure (h : served C hr b w s (1,1))
    (v u : List Bool) {d e p : Fin 4}
    (l : play v (held 0) = held d) (r : play v (held 1) = held e)
    (later : play u (play v earlyStage) = held p)
    (diff : ¬(InClass C gTwo (launch b) ⟨gTwo,(left w v).append readFirst⟩ ↔
      InClass C gTwo (launch b) ⟨gTwo,(right w v).append readFirst⟩)) :
    joined C hr b (left w v) (control w v)
      (finish v (finish withdraw s)) (finish v (after 0 s)) := by
  obtain ⟨x,y,z,g⟩ := comparison h v
  have eq : play v earlyStage = play v (held 2) := by
    by_contra ne
    have k := (protectedResponse v u l r later ne).1
    apply diff
    exact (readCut x 0).1.trans ((iff_of_eq (congrArg (fun t => t = true) k)).trans
      (readCut y 0).1.symm)
  rw [eq] at x
  exact identical x z g

theorem preserves (h : served C hr b w s (1,1))
    (v u : List Bool) {d e p : Fin 4}
    (l : play v (held 0) = held d) (r : play v (held 1) = held e)
    (later : play u (play v earlyStage) = held p)
    (keep : residual C (finish v (finish withdraw s)) ≠ residual C (finish v (after 0 s))) :
    (InClass C gTwo (launch b) ⟨gTwo,(left w v).append readFirst⟩ ↔
      InClass C gTwo (launch b) ⟨gTwo,(right w v).append readFirst⟩) ∧
    (∀ i : Fin 4, play v (held i) = held (i+d)) ∧
    ((d = 0 ∧ updates v ≤ 2) ∨ (d = 2 ∧ updates v = 8)) := by
  obtain ⟨x,y,z,g⟩ := comparison h v
  have ne : play v earlyStage ≠ play v (held 2) := by
    intro eq
    rw [eq] at x
    exact keep (identical x z g).2.2.2.1
  obtain ⟨k,t⟩ := protectedResponse v u l r later ne
  exact ⟨(readCut x 0).1.trans ((iff_of_eq (congrArg (fun a => a = true) k)).trans
    (readCut y 0).1.symm),t⟩

end Seeker.Response284

/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
title: The executed fanout, meeting and flag computation preserve the full task and the entire three-key budget
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: The executed fanout, meeting and flag computation preserve the full task and the entire three-key budget. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoPortIndicatorsAndOneCommonReceiverRead

set_option autoImplicit false

namespace Seeker.Meet317

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem weaken (p : paid C hr x w s) : Persistence307.paid C hr x w s :=
  ⟨p.1,p.2.1,p.2.2.1.1,p.2.2.2⟩

theorem attach (p : Persistence307.paid C hr x w s)
    (v : Local) (m : Memory) (e : Executes step v s (s.1,m))
    (h : ∀ i, value (m.1 i) = true) (c : charge v ⊆ keys) :
    Persistence307.paid C hr x (w.append v) (s.1,m) := by
  have all := (executes_append step w v x (s.1,m)).mpr ⟨s,p.1,e⟩
  have cost : charge (w.append v) = keys := by
    rw [charge_append,p.2.2.2.1,Finset.union_eq_left.mpr c]
  refine ⟨all,⟨⟨_,all⟩,?_⟩,taskWith C hr s m p.2.2.1 h,cost,?_,?_⟩
  · change calibration gTwo (charge (w.append v)) ≤ cap C gTwo
    rw [cost,← p.2.2.2.1]
    exact p.2.1.2
  · intro ε
    change ε * calibration gTwo (charge (w.append v)) = 3 * ε
    rw [cost,ServingMotion.exact_bill site,mul_comm]
  · intro t u
    rw [Close124.fitsAfter C _ all,cost]
    rfl

theorem applyWire (p : Persistence307.paid C hr x w s)
    (f : Lead) (h : ∀ i, value ((runAt f s).2.1 i) = true) :
    Persistence307.paid C hr x (w.append (wireAt f)) (runAt f s) := by
  apply attach p (wireAt f) (runAt f s).2 ⟨runAt f s,⟨trivial,rfl⟩,rfl⟩ h
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators f)) ∪ ∅ ⊆ keys
  rw [Finset.union_empty]
  exact Dispatch.wireCost f

theorem paidCuts (p : paid C hr x w s) (a b : Bool) :
    Persistence307.paid C hr x (branch w a b) (banks a b s) ∧
    Persistence307.paid C hr x (joined w a b) (output a b s) ∧
    Persistence307.paid C hr x (viewed w a b) (marked a b s) := by
  have u := applyWire (weaken p) (fork a b) (fun _ => rfl)
  have v := applyWire u meet (fun _ => rfl)
  exact ⟨u,v,applyWire v flags (fun _ => rfl)⟩

end Seeker.Meet317

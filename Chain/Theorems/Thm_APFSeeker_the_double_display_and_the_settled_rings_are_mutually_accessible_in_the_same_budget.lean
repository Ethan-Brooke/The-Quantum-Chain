/-
APF Foundation Ledger — private research, Seeker 196
name: APFSeeker_the_double_display_and_the_settled_rings_are_mutually_accessible_in_the_same_budget
title: The double display and settled rings are mutually accessible at the original price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, native Trial150, Sib 495 Part 10 and record 155. Supplied original receiver.
status: Proved for private research on the stated readings.
statement: The sign store is not a simultaneous fixed point of both native rings. One more wire restores the held pair, and routing again reproduces the literal stored room.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No independent receiver creation.
-/
import Definitions.Def_APFSeeker_RestoringTheTwoNativeRingsAfterTheDoubleDisplay
import Theorems.Thm_APFSeeker_the_original_trial_serves_and_presents_both_relay_members_at_three_keys

set_option autoImplicit false

namespace Seeker.Relay196

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators numOfTwo signZ firstOf secondOf readsCell Wire)
open APFPaper6.TurnRule3 (Num4)
open APFPaper6.MarkWorld (relay)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Frame194 (Pair paired reading served)
open APFPaper5.K1.SideAndRing (held)

theorem recoverRuns (s : Room) : Executes step recoverWord s (reopened s) :=
  ⟨_, ⟨trivial,rfl⟩,rfl⟩

theorem recoverCost : charge recoverWord ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators recoverWire)) ∪ ∅ ⊆ keys
  simpa only [Finset.union_empty] using Seeker.Dispatch.wireCost recoverWire

theorem redisplay (s : Room) : moved tap (reopened (moved tap s)) = moved tap s := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    fin_cases i <;> rfl
  · funext j
    fin_cases j <;> rfl

theorem columns (s : Room) (k : Fin 2) (p : Fin 4) (e : Prepare150.atPhase k s p) :
    (!(context89 s.2 k).2 3) = (context89 s.2 k).2 2 ∧
    (!(context89 s.2 k).2 7) = (context89 s.2 k).2 6 := by
  unfold Prepare150.atPhase at e
  rw [e]
  exact (show ∀ q : Fin 4, (!eight q 3) = eight q 2 ∧ (!eight q 7) = eight q 6
    by decide +kernel) p

theorem restored {s : Room} {a : Pair} (h : paired s a) :
    paired (reopened (moved tap s)) a := by
  obtain ⟨c,d⟩ := columns s 0 _ h.1
  refine ⟨Eq.trans ?_ h.1,Eq.trans ?_ h.2⟩
  · refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> first | rfl | exact c | exact d
  · refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl

theorem displayBoundary {s : Room} {a : Pair} (h : paired s a) :
    ¬ (∀ k, held (context89 (moved tap s).2 k)) := by
  intro both
  obtain ⟨p,left⟩ := Prepare150.phaseExists 0 _ (both 0)
  obtain ⟨q,right⟩ := Prepare150.phaseExists 1 _ (both 1)
  have l : (!value (s.2.2 4)) = value (s.2.2 13) := (columns _ _ p left).1
  have r : (!value (s.2.2 4)) = value (s.2.2 12) := (columns _ _ q right).1
  have o : (!value (s.2.2 13)) = value (s.2.2 12) := (columns s 1 _ h.2).1
  have bad : (!value (s.2.2 13)) = value (s.2.2 13) := o.trans (r.symm.trans l)
  exact (show ∀ v : Bool, (!v) ≠ v by decide +kernel) _ bad

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem restorePaid (h : served C hr b w s a) {v : LocalWord}
    (done : Complete C hr b v (bank s)) :
    served C hr b (v.append recoverWord) (reopened (bank s)) (a.1,a.2+1) ∧
    Complete C hr b ((v.append recoverWord).append (send tap)) (bank s) ∧
    ¬ (∀ k, held (context89 (bank s).2 k)) := by
  have u := Frame194.secondPaid h
  have own : ∀ i, value ((reopened (bank s)).2.1 i) = true := by
    intro i
    fin_cases i
    · exact u.2.1 0
    · exact u.2.1 1
  have sat := Series150.keepsTask C hr (bank s) (reopened (bank s)) rfl own done.2.2.1
  have back := addRun C hr b _ _ _ _ done (recoverRuns _) recoverCost sat
  have again := sendPaid back own tap
  have same : moved tap (reopened (bank s)) = bank s := redisplay _
  rw [same] at again
  exact ⟨⟨back,own,restored u.2.2⟩,again,displayBoundary u.2.2⟩

end Seeker.Relay196

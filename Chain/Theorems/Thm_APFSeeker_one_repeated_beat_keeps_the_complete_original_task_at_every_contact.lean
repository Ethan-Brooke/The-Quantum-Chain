/-
APF Foundation Ledger — private research, Seeker 288
name: APFSeeker_one_repeated_beat_keeps_the_complete_original_task_at_every_contact
title: Every beat executes a source step, the fixed wire and one partner step on the original prefix
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 286 and 287 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Every beat executes a source step, the fixed wire and one partner step on the original prefix. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_guarded_lag_wire_listens_to_the_drive_and_the_two_outputs_and_keeps_no_extra_key

set_option autoImplicit false

namespace Seeker.Raw288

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
open Seeker.Response284 Seeker.Raw286 Seeker.Raw287

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r u : Stage} {p q : Fin 4}

theorem wired (m : Option Bool) (h : atCut C hr b w s r u) :
    atCut C hr b (w.append (contactW m)) (connect m s) r (flag m r u.1,u.2) := by
  have e : Executes step (contactW m) s (connect m s) := ⟨_,⟨trivial,rfl⟩,rfl⟩
  have c : charge (contactW m) ⊆ keys := by rw [noCharge]; exact Finset.empty_subset _
  have lit : ∀ i, value ((connect m s).2.1 i) = true := by
    intro i
    fin_cases i <;> exact h.2.1 _
  have task := Series150.keepsTask C hr s (connect m s) rfl lit h.1.2.2.1
  refine ⟨addRun C hr b _ _ _ _ h.1 e c task,lit,?_,?_⟩
  · have x : context89 (connect m s).2 0 = context89 s.2 0 := by
      refine Prod.ext rfl ?_
      funext i
      fin_cases i <;> rfl
    exact x.trans h.2.2.1
  · rw [contactSign m s (h.2.1 1),h.2.2.1,h.2.2.2]

theorem front (h : atCut C hr b w s r u) :
    atCut C hr b (w.append (atom false)) (advance false s) (command false r) u := by
  obtain ⟨e,c,g,f,j,l⟩ := one false s (h.2.1 0)
  have cheap : charge (atom false) ⊆ keys := by rw [c]; exact Finset.empty_subset _
  have lit : ∀ i, value ((advance false s).2.1 i) = true := by rw [f]; exact h.2.1
  have task := Series150.keepsTask C hr s _ g lit h.1.2.2.1
  exact ⟨addRun C hr b _ _ _ _ h.1 e cheap task,lit,
    l.trans (congrArg (command false) h.2.2.1), j.trans h.2.2.2⟩

theorem backStep (h : atCut C hr b w s r u) :
    atCut C hr b (w.append (.single (tick 1))) (act (tick 1) s) r (command false u) := by
  have e : Executes step (.single (tick 1)) s (act (tick 1) s) := ⟨_,⟨trivial,rfl⟩,rfl⟩
  have c : charge (.single (tick 1)) ⊆ keys := by
    change keptFrag _ _ _ (tick 1) ∪ ∅ ⊆ keys
    rw [Split150.keptTick,Finset.empty_union]
    exact Finset.empty_subset _
  have lit : ∀ i, value ((act (tick 1) s).2.1 i) = true := by
    intro i
    fin_cases i <;> exact h.2.1 _
  have task := Series150.keepsTask C hr s (act (tick 1) s) rfl lit h.1.2.2.1
  refine ⟨addRun C hr b _ _ _ _ h.1 e c task,lit,?_,?_⟩
  · have x : context89 (act (tick 1) s).2 0 = context89 s.2 0 := by
      refine Prod.ext rfl ?_
      funext i
      fin_cases i <;> rfl
    exact x.trans h.2.2.1
  · rw [Split150.tickReading,h.2.2.2]
    rfl

theorem paidBeat (a : Bool) (h : atCut C hr b w s r u) :
    atCut C hr b (w.append (beatW a)) (beat a s) (command false r)
      (command false (flag (some a) (command false r) u.1,u.2)) := by
  rw [beatW,← Word.append_assoc,← Word.append_assoc]
  exact backStep (wired (some a) (front h))

theorem arm (h : served C hr b w s (p,q)) :
    served C hr b (w.append clearW) (cleared s) (p,target false q) := by
  have d := turnsOther (wired none (fromHeld h))
  rw [flag,(partnerFinish false q).1] at d
  rw [clearW,← Word.append_assoc]
  exact asHeld d

end Seeker.Raw288

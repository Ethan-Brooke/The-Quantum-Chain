/-
APF Foundation Ledger — private research, Seeker 288
name: APFSeeker_one_original_feedback_and_four_identical_beats_complete_each_source_knock
title: The two settings execute the same original source update with and without detection
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 286 and 287 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The two settings execute the same original source update with and without detection. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_repeated_beat_keeps_the_complete_original_task_at_every_contact
import Theorems.Thm_APFSeeker_the_first_response_sets_the_sign_and_the_others_cannot_erase_it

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

theorem beginRun (h : served C hr b w s (p,q)) :
    atCut C hr b (w.append beginW) (startTurn s) (command true (held p)) (held q) := by
  have e : Executes step beginW s (startTurn s) := ⟨_,⟨trivial,rfl⟩,rfl⟩
  have c : charge beginW ⊆ keys := by
    change keptFrag _ _ _ (Split150.feedback 0) ∪ ∅ ⊆ keys
    rw [Split150.keptFeedback,Finset.union_empty,
      ← Knock132.nativeCharge]
    exact Knock132.nativeCost 0
  have lit : ∀ i, value ((startTurn s).2.1 i) = true := by
    intro i
    fin_cases i <;> exact h.2.1 _
  have task := Series150.keepsTask C hr s (startTurn s) rfl lit h.1.2.2.1
  refine ⟨addRun C hr b _ _ _ _ h.1 e c task,lit,?_,?_⟩
  · have a : context89 s.2 0 = held p := h.2.2.1
    rw [startTurn,Split150.feedbackReading,a]
    rfl
  · have a : context89 (startTurn s).2 1 = context89 s.2 1 := by
      refine Prod.ext rfl ?_
      funext i
      fin_cases i <;> rfl
    exact a.trans h.2.2.2



theorem firstHit (h : served C hr b w s (p,q)) (a : Bool) :
    atCut C hr b ((w.append beginW).append (beatW a)) (beat a (startTurn s))
      (play withdraw (held p)) (command false (input q || a,(held q).2)) := by
  have e := paidBeat a (beginRun h)
  have t := pairedFirst p q a
  have d := congrArg Prod.snd t
  change command false (flag (some a) (command false (command true (held p))) (held q).1,
    (held q).2) = _ at d
  rw [d] at e
  exact e

theorem fourBeats (a : Bool) (h : atCut C hr b w s r u) :
    let f := fun z : Stage × Stage => pairStep a z.1 z.2
    let v := (((w.append (beatW a)).append (beatW a)).append (beatW a)).append (beatW a)
    let z := beat a (beat a (beat a (beat a s)))
    atCut C hr b v z (f^[4] (r,u)).1 (f^[4] (r,u)).2 :=
  paidBeat a (paidBeat a (paidBeat a (paidBeat a h)))

theorem blockRun (h : served C hr b w s (p,q)) (a c : Bool) :
    served C hr b (w.append (blockW a c)) (blockEnd a s c) (nextPair a p q c) := by
  cases c
  · have d : atCut C hr b (w.append (beatW a)) (beat a s)
        (pairStep a (held p) (held q)).1 (pairStep a (held p) (held q)).2 :=
      paidBeat a (fromHeld h)
    rw [(table p q a).1] at d
    exact asHeld (i := p) (j := q) d
  · have d := fourBeats a (beginRun h)
    dsimp only at d
    have k := (table p q a).2
    dsimp only at k
    rw [k] at d
    rw [blockW,← Word.append_assoc,← Word.append_assoc,← Word.append_assoc,← Word.append_assoc]
    exact asHeld (i := p+1) (j := target (input q || a) q) d

end Seeker.Raw288

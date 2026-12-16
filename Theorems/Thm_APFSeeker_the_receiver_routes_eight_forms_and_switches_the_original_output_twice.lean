/-
APF Foundation Ledger — private research, Seeker 196
name: APFSeeker_the_receiver_routes_eight_forms_and_switches_the_original_output_twice
title: Native routing, a reversible display and both paid prefixes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, native Trial150, Sib 495 Part 10 and record 155. Supplied original receiver.
status: Proved for private research on the stated readings.
statement: The four new outputs remain in the same physical memory while the other four are at the usual output. The original task holds at each routing boundary.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No independent receiver creation.
-/
import Definitions.Def_APFSeeker_TwoBanksOnTheOriginalReceiver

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

theorem sendRuns (f : Line → Line) (s : Room) : Executes step (send f) s (moved f s) := by
  refine ⟨moved f s, ⟨trivial, Prod.ext rfl (Prod.ext ?_ ?_)⟩, rfl⟩
  · funext i
    fin_cases i <;> rfl
  · funext j
    have h : ∀ k : Line, s.2.2 k = APFMark.Inside.drawCell (1,17) s.2 (.var (2 + k.val)) := by
      intro k
      fin_cases k <;> rfl
    exact h (f j)

theorem sendCost (f : Line → Line) : charge (send f) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (route f))) ∪ ∅ ⊆ keys
  simpa only [Finset.union_empty] using Seeker.Dispatch.wireCost (route f)

theorem twice (s : Room) : moved flip (moved flip s) = s := by
  have invol : ∀ i, flip (flip i) = i := by decide +kernel
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  change s.2.2 (flip (flip i)) = _
  exact congrArg (fun k : Line => s.2.2 k) (invol i)

theorem shown (s : Room) : reading (moved flip s) = backSigns s ∧
    backSigns (moved flip s) = reading s := ⟨rfl,rfl⟩

theorem positions : ([4,8,13,17,3,7,12,16] : List Line).Nodup := by decide +kernel

theorem storeRuns (s : Room) : Executes step storeWord s (bank s) := by
  exact (executes_append step _ _ _ _).mpr
    ⟨_, Knock132.nativeRuns 1 s, sendRuns tap (after 1 s)⟩

theorem presentRuns (s : Room) : Executes step present s (bank s) := by
  apply (executes_append step _ _ _ _).mpr
  refine ⟨moved flip (bank s), (executes_append step _ _ _ _).mpr
    ⟨_, storeRuns s, sendRuns flip (bank s)⟩, ?_⟩
  simpa only [twice] using sendRuns flip (moved flip (bank s))

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem sendPaid (h : Complete C hr b w s) (on : ∀ i, value (s.2.1 i) = true)
    (f : Line → Line) : Complete C hr b (w.append (send f)) (moved f s) :=
  addRun C hr b _ _ _ _ h (sendRuns f s) (sendCost f)
    (Series150.keepsTask C hr s (moved f s) rfl on h.2.2.1)

theorem storePaid (h : served C hr b w s a) :
    Complete C hr b (w.append storeWord) (bank s) := by
  have paid := Frame194.secondPaid h
  have done := sendPaid paid.1 paid.2.1 tap
  rwa [Word.append_assoc] at done

theorem presentPaid (h : served C hr b w s a) :
    Complete C hr b ((w.append storeWord).append (send flip)) (moved flip (bank s)) ∧
    Complete C hr b (w.append present) (bank s) := by
  have on : ∀ i, value ((bank s).2.1 i) = true := (Frame194.secondPaid h).2.1
  have middle := sendPaid (storePaid h) on flip
  have finish := sendPaid middle on flip
  refine ⟨middle, ?_⟩
  simpa only [twice, present, Word.append_assoc] using finish

end Seeker.Relay196

/-
APF Foundation Ledger — private research, Seeker 197
name: APFSeeker_four_ordinary_ticks_settle_each_loaded_ring
title: Four ordinary E4 updates settle a ring from its loaded input and leave the other ring unchanged
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 196, the original ring tick, the two-bank reading, Paper 6 SideOpen and Sib Part 10.
statement: Four ordinary E4 updates settle a ring from its loaded input and leave the other ring unchanged. Original supplied receiver and chosen mark wiring only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheRelayReadByTheInputsOfTheTwoRings

set_option autoImplicit false

namespace Seeker.Drive197

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators signZ Wire runWire drawCell)
open APFPaper6.TurnRule3 (Num4 weight)
open APFPaper6.MarkWorld (relay SideOpen partOn)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Frame194 (Pair paired reading served vector)
open Seeker.Relay196 (bank members present reopened recoverWire)
open APFSib.Undoing (famSum)
open APFOne.RelativeRead (eqE)
open Seeker.Split150 (tick)

theorem runFour (k : Fin 2) (s : Room) : Executes step (four k) s (advance k s) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem fourCharge (k : Fin 2) : charge (four k) = ∅ := by
  rw [four,charge_append,Split150.tailCharge,Finset.union_empty]

theorem sameListed (k : Fin 2) (s : Room) : (advance k s).2.1 = s.2.1 := by
  have fixed (t : Room) : (act (tick k) t).2.1 = t.2.1 := by
    funext i
    fin_cases k <;> fin_cases i <;> rfl
  simp only [advance,fixed]

theorem untouched (k i : Fin 2) (ne : i ≠ k) (s : Room) :
    context89 (advance k s).2 i = context89 s.2 i := by
  simp only [advance,fun t => Profile186.other t k i ne]

theorem loadedStep (p : Fin 4) (d : Bool) :
    (!(input p == d),settle eightStep (!(input p == d)) 4 (eight p)) =
    (input (next p d),eight (next p d)) := by
  refine Prod.ext ?_ ?_
  · fin_cases p <;> cases d <;> decide +kernel
  · funext j
    fin_cases p <;> cases d <;> fin_cases j <;> decide +kernel

theorem stepAt (s : Room) (k : Fin 2) (p : Fin 4) (d : Bool)
    (h : context89 s.2 k = (!(input p == d),eight p)) :
    context89 (advance k s).2 k = (input (next p d),eight (next p d)) := by
  simp only [advance,Split150.tickReading,h]
  exact loadedStep p d

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem advancePaid (h : Complete C hr b w s) (on : ∀ i, value (s.2.1 i) = true) (k : Fin 2) :
    Complete C hr b (w.append (four k)) (advance k s) := by
  have listed : ∀ i, value ((advance k s).2.1 i) = true := by
    rw [sameListed]
    exact on
  apply addRun C hr b _ _ _ _ h (runFour k s)
  · rw [fourCharge]
    exact Finset.empty_subset _
  · apply Series150.keepsTask C hr s (advance k s) _ listed h.2.2.1
    fin_cases k <;> rfl

end Seeker.Drive197

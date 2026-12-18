/-
APF Foundation Ledger — private research, Seeker 286
name: APFSeeker_after_any_shared_sequence_of_knocks_and_exchanges_the_partner_decides_what_survives
title: After source completion, all paid futures agree exactly when the partner phases agree
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 284 and 285 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: After source completion, all paid futures agree exactly when the partner phases agree. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_first_native_tick_and_the_three_remaining_updates_have_the_exact_knock_endpoint

set_option autoImplicit false

namespace Seeker.Raw286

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
open Seeker.Response284

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r q : Stage} {p : Fin 4}

open Seeker.Own281 (Move run spell turns repeatWord)

theorem classify {v : LocalWord} {z : Room} {i j : Fin 4}
    (a : served C hr b w s (2,i)) (d : served C hr b v z (2,j))
    (g : s.1 = z.1) (t : List Move) :
    let x := run t s
    let y := run t z
    let l := w.append (spell t)
    let m := v.append (spell t)
    served C hr b l x (turns t (2,i)) ∧ served C hr b m y (turns t (2,j)) ∧
    (residual C x = residual C y ↔ i = j) ∧
    (joined C hr b l m x y ↔ i = j) := by
  have u := Own281.runPaid a t
  have k := Own281.runPaid d t
  have back : residual C (run t s) = residual C (run t z) → i = j :=
    fun h => congrArg Prod.snd (Own281.injective t (Frame194.recover u k h))
  have fwd : i = j → joined C hr b (w.append (spell t)) (v.append (spell t))
      (run t s) (run t z) := by
    rintro rfl
    exact Own281.samePhase u k ((Own281.runGrid t s).trans
      (g.trans (Own281.runGrid t z).symm))
  exact ⟨u,k,⟨back,fun e => (fwd e).2.2.2.1⟩,⟨fun h => back h.2.2.2.1,fwd⟩⟩

theorem asHeld {i j : Fin 4} (h : atCut C hr b w s (held i) (held j)) :
    served C hr b w s (i,j) := h

theorem fromHeld {i j : Fin 4} (h : served C hr b w s (i,j)) :
    atCut C hr b w s (held i) (held j) := h

theorem lateRun (h : served C hr b w s (1,p)) :
    atCut C hr b (later w) (after 0 s) (held 2) (held p) :=
  fromHeld (i := 2) (j := p) (firstPaid h)

theorem ordinary {v : LocalWord} {z : Room}
    (e : atCut C hr b w s earlyStage (held p)) (d : atCut C hr b v z (held 2) (held p))
    (g : s.1 = z.1) :
    let l := w.append (program waitThree)
    let m := v.append (program waitThree)
    let x := rest s
    let y := rest z
    served C hr b l x (2,p) ∧ served C hr b m y (2,p) ∧
    joined C hr b l m x y ∧
    ∀ t : List Move,
      joined C hr b (l.append (spell t)) (m.append (spell t)) (run t x) (run t y) ∧
      joined C hr b l ((l.append (spell t)).append (repeatWord (spell t) 7))
        x ((run t)^[7] (run t x)) := by
  have a := waiting e
  rw [settleFirst.1] at a
  have f := waiting d
  rw [stutter] at f
  have u := asHeld a
  have k := asHeld f
  have gx : (rest s).1 = (rest z).1 := ((many waitThree s (e.2.1 0)).2.2.1).trans
    (g.trans (many waitThree z (d.2.1 0)).2.2.1.symm)
  exact ⟨u,k,Own281.samePhase u k gx,
    fun t => ⟨(classify u k gx t).2.2.2.mpr rfl,(Own281.restore u t).2⟩⟩

end Seeker.Raw286

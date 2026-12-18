/-
APF Foundation Ledger — private research, Seeker 286
name: APFSeeker_a_positive_test_on_the_partner_distinguishes_the_two_returns_while_every_ordinary_move_keeps_the_difference
title: The old answer can be read on the partner after completion and remains distinguishable under every common move
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 284 and 285 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The old answer can be read on the partner after completion and remains distinguishable under every common move. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_contact_stores_the_first_low_response_and_fixes_every_pair_at_rest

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

open Seeker.Own281 (Move run spell)

theorem paidRead {i : Fin 4} (h : served C hr b w s (i,p)) :
    (InClass C gTwo (launch b) ⟨gTwo,w.append witnessRead⟩ ↔ (held p).2 2 = true) ∧
    ((held p).2 2 = true → Complete C hr b (w.append witnessRead) s) ∧
    charge (w.append witnessRead) = keys := by
  have e : Cells151.bit s (.inr (Timed150.j 1 2)) = (held p).2 2 :=
    (Timed150.rawGate 1 2 s).trans (congrFun (congrArg Prod.snd h.2.2.2) 2)
  have a := Cells151.completeRead C hr b w s h.1 (.inr (Timed150.j 1 2))
  rw [e] at a
  exact a

theorem lasting (h : served C hr b w s (1,p)) (t : List Move) :
    let x := saved (begun s)
    let y := saved (after 0 s)
    let l := (earlier w).append remember
    let m := (later w).append remember
    served C hr b (l.append (spell t)) (run t x) (Own281.turns t (2,p+1)) ∧
    served C hr b (m.append (spell t)) (run t y) (Own281.turns t (2,p)) ∧
    residual C (run t x) ≠ residual C (run t y) := by
  have g : (saved (begun s)).1 = (saved (after 0 s)).1 :=
    (intact (begun s)).2.trans (intact (after 0 s)).2.symm
  obtain ⟨u,k,e,_⟩ := classify (onEarly h).1 (onLate h) g t
  have a : p+1 ≠ p := by fin_cases p <;> decide
  exact ⟨u,k,fun i => a (e.mp i)⟩

theorem reading (h : served C hr b w s (1,1)) :
    let l := (earlier w).append remember
    let m := (later w).append remember
    served C hr b (l.append witnessRead) (saved (begun s)) (2,2) ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,m.append witnessRead⟩ ∧
    charge (m.append witnessRead) = keys := by
  have a := (onEarly h).1
  have d := paidRead (onLate h)
  exact ⟨⟨(paidRead a).2.1 rfl,a.2⟩,
    fun i => Bool.false_ne_true ((show (held 1).2 2 = false from rfl).symm.trans (d.1.mp i)),d.2.2⟩

end Seeker.Raw286

/-
APF Foundation Ledger — private research, Seeker 280
name: APFSeeker_RawFormProbesAndTheZeroRecordReturnOfTheTwoRings
title: Raw agreement tests on a pair of rings and a return that preserves the listed sides
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 279 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: Raw agreement tests on a pair of rings and a return that preserves the listed sides. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_neither_order_must_return_and_keeping_the_paid_answer_would_force_a_distinct_way_if_all_else_returns

set_option autoImplicit false

namespace Seeker.Raw280

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

/-- Transfer of syntactic agreement between two pairs of raw memories. -/
def Transfers (m n a b : Memory) : Prop :=
  (∀ i, m.1 i = n.1 i → a.1 i = b.1 i) ∧
  (∀ j, m.2 j = n.2 j → a.2 j = b.2 j)

def side (i : Fin 2) (m : Memory) : Bool :=
  sideAt twoModulators.dims twoModulators.content i m

/-- Auxiliary inputs for a universal side-change test, never run as trials. -/
def control (on : Bool) : Memory :=
  (fun _ => .blank, fun j => if on && (j.val % 9 == 0) then .cross .blank else .blank)

/-- Hold the listed cells fixed. At the two feedback positions write
    (not own) AND old. At each gate use the phase-zero layout of 279. -/
def foldWire : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    if j.val % 9 = 0 then
      .cross (.beside (.var (owner j).val) (.cross (.var (2 + j.val))))
    else redraw.2 j)

def foldWord : LocalWord := .single (.marks (0,0) (.wire twoModulators foldWire))

def folded (s : Room) : Room :=
  (s.1,runWire twoModulators.dims foldWire s.2)

/-- A syntactic witness that a merger would lose a listed side on some
    auxiliary inputs. The equality transports only the type of the memory. -/
def Flag (i : Fin 2) (b : MCtx) (m n : APFMark.Words.St b) : Prop :=
  ∃ (e : b = twoModulators) (a c : Memory),
    Transfers (cast (congrArg APFMark.Words.St e) m)
      (cast (congrArg APFMark.Words.St e) n) a c ∧ side i a ≠ side i c

end Seeker.Raw280

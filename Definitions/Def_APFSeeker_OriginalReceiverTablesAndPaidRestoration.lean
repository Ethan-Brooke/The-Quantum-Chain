/-
APF Foundation Ledger — private research, Seeker 304
name: APFSeeker_OriginalReceiverTablesAndPaidRestoration
title: Tables on the original receiver and the meaning of one common return
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, R115 and master 215307ec.
statement: Only interior values enter the table. Both listed forms pass through literally. The restore test includes the original complete prefix and every future.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_admitted_exchange_undoes_every_settled_turn_of_both_signs_at_the_whole_original_bill

set_option autoImplicit false

namespace Seeker.Return304
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

open Seeker.Record300
open APFMark.Inside (twoModulators Wire)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Split150 (tick)
open APFSib.E4Ring (ofCode)
open Seeker.Interface149 (input eight)
open Seeker.Prepare150 (nextPhase atPhase knocks)

open Seeker.Latch301
open APFPaper1.Enforce
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord KeepsNoRecord)

open Seeker.Recovery302
open APFSib.Basement (HeldOnD ReEnters)
open APFMark.Inside (runWire)

open Seeker.Reentry303

variable {C : NNReal} {n : Fin 4}

abbrev Bits := Fin 18 → Bool

def bits (x : Room) : Bits := fun i => value (x.2.2 i)

def litAt (x : Room) : Prop := ∀ i, value (x.2.1 i) = true

def readExpr (x : Room) (e : Expr) : Bool :=
  value (APFMark.Inside.drawCell twoModulators.dims x.2 e)

def pinBit (i : Fin 18) : Expr := .var (2 + i.val)

def both (a b : Expr) : Expr := .cross (.beside (.cross a) (.cross b))

def selectBit (p a b : Expr) : Expr :=
  .beside (both p a) (both (.cross p) b)

/-- Both listed places are tested in the wire itself. -/
def enabled : Expr := both (.var 0) (.var 1)

/-- The table may change either drive. Off the lit sector the wire leaves
each interior value alone, so its kept set is computed on the full domain. -/
def guarded (e : Fin 18 → Expr) : Wire twoModulators.dims :=
  (fun i => .var i.val, fun i => selectBit enabled (e i) (pinBit i))

def oneWire (u : Wire twoModulators.dims) : Fr gTwo gTwo :=
  .marks (0,0) (.wire twoModulators u)

def push (u : Wire twoModulators.dims) (x : Room) : Room := act (oneWire u) x

def instruction (u : Wire twoModulators.dims) : LocalWord := .single (oneWire u)

/-- This predicate compares the two whole histories, including the earlier bill. -/
def restored (C : NNReal) (hr : Respects C) (b : Bool) (p q : LocalWord)
    (x z : Room) : Prop :=
  Complete C hr b q z ∧ agrees z x ∧ InClass C gTwo z = InClass C gTwo x ∧
  ∀ {g : Ctx} (w : Word Fr gTwo g),
    InClass C gTwo (launch b) ⟨g,q.append w⟩ ↔
    InClass C gTwo (launch b) ⟨g,p.append w⟩

/-- A single fixed word for the entire family. -/
def commonReturn {I : Type} (C : NNReal) (hr : Respects C) (b : Bool)
    (p q : I → LocalWord) (x y : I → Room) : Prop :=
  ∃ u : Wire twoModulators.dims, charge (instruction u) = ∅ ∧
    ∀ i, Executes step (instruction u) (y i) (push u (y i)) ∧
      restored C hr b (p i) ((q i).append (instruction u)) (x i) (push u (y i))

end Seeker.Return304

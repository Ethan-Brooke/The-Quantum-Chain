/-
APF Foundation Ledger — private research, Seeker 297
name: APFSeeker_TheInnerCopyInTheSelectionWireAndTheTwoOriginalArrivals
title: The inner copy in the selection wire and the two original arrivals
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295, 296 and master c9a3405e.
statement: The inner copy in the selection wire and the two original arrivals. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_selective_loss_persists_at_every_aligned_flight_length_on_the_original_trial

set_option autoImplicit false

namespace Seeker.Return297

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)
open Seeker.Track294 (view turn checked)
open APFSib.Predictor (run SameFuture)
open Seeker.Contact (Memory)
open APFMark.Inside (drawCell sideAt)
open Seeker.Track294 (afterTwo twiceRoom twiceWord)
open Seeker.Fold296
open APFOne.ReturnTest
open APFOne.FieldContinuation (terminal Tree answer)

/-- A mathematical inspection of the left branch of a written gate.
    A native wire has no pattern match on a raw form. -/
def peel : Form → Form
  | .beside (.cross (.beside _ (.cross f))) _ => f
  | _ => .blank

/-- The drive cells pass through unchanged. -/
def priorCells (r : Room) (j : Fin 18) : Form :=
  if j.val = 0 ∨ j.val = 9 then r.2.2 j else peel (r.2.2 j)

def insideAnswer (r : Room) : Bool :=
  value (priorCells r 0) == value (priorCells r 13)

def arrived (s : Room) (n : ℕ) (k : Bool) : Room :=
  room101 n (twiceRoom s k)

def before (w : LocalWord) (n : ℕ) (k : Bool) : LocalWord :=
  (twiceWord w k).append (laps101 n)

def cut (s : Room) (n : ℕ) (k : Bool) := result (arrived s n k)
def history (w : LocalWord) (n : ℕ) (k : Bool) := (before w n k).append send

/-- Equality of later native tests from two rooms includes equality of the reached
    grid and book, of every cell value, and of every answer of the existing tree. -/
def stillAlike (x y : Room) : Prop :=
  ∀ {g : Ctx} (u : Word Fr gTwo g),
    ((∃ p, Executes step u x p) ↔ ∃ q, Executes step u y q) ∧
    ∀ p q, Executes step u x p → Executes step u y q →
      agrees p q ∧ (∀ D, InClass D g p = InClass D g q) ∧
      ∀ (A : Type) (t : Tree A g), answer t p = answer t q

end Seeker.Return297

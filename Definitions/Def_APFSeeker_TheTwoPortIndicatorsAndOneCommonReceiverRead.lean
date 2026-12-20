/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_TheTwoPortIndicatorsAndOneCommonReceiverRead
title: Two internal cells indicate the presence of a signed entry at the two ports
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: Two internal cells indicate the presence of a signed entry at the two ports. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoRawSignBanksAndTheirTwoSignedSumsAtOneReceiver

set_option autoImplicit false

namespace Seeker.Meet317

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231

/-- Distinct bits in a rail pair mean a nonzero entry, independently of its sign. -/
def presentAt (n : ℕ) (i j : Fin 2) : Expr := .cross (eqSign (tap n i j) (tap (n+1) i j))

def anyHere (n : ℕ) : Expr :=
  .beside (.beside (presentAt n 0 0) (presentAt n 0 1))
          (.beside (presentAt n 1 0) (presentAt n 1 1))

def flags : Lead :=
  (fun _ => .cross .blank,fun j =>
   if j = 16 then anyHere 0 else if j = 17 then anyHere 2 else .var (2 + j.val))

def index (d : Bool) : Fin 18 := if d then 17 else 16

def marked (a b : Bool) (s : Room) := runAt flags (output a b s)
def lit (s : Room) (d : Bool) := value (s.2.2 (index d))

def branch (w : Local) (a b : Bool) := w.append (wireAt (fork a b))
def joined (w : Local) (a b : Bool) := (branch w a b).append (wireAt meet)
def viewed (w : Local) (a b : Bool) := (joined w a b).append (wireAt flags)

def examine (d : Bool) : Lead :=
  (fun _ => .var (2+(index d).val),fun j => .var (2 + j.val))

def read (d : Bool) : Local :=
  Word.cons (.marks (0,0) (.wire twoModulators (examine d)))
    (Word.single (.marks (0,0) (.read twoModulators 0)))

def seen (d : Bool) (s : Room) := runAt (examine d) s

def run (w : Local) (a b : Bool) := ((viewed w a b).append (read false)).append (read true)

def last (s : Room) := seen true (seen false (marked false true s))

end Seeker.Meet317

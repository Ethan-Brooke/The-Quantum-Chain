/-
name: APFVoid_KnocksOfTheTwoMembersCountedByFourAndTheWiresThatDoThemOnTheKeptCells
title: Knocks of the two members counted by four, and the wires that do them on the kept cells
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, when a half turn of the original joint has a step of its own, Closet 77e41074e, void/knock-after-keeper-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Count, rotate, compatible: a count of knocks, the signs after it, and when the two counts have one parity. bit: what a kept cell reads.
 2. Gate, xorGate, prev, lateTag, gate, wire: forms made of the kept cells, and the one wire for each pair of counts.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Theorems.Thm_APFVoid_two_paid_histories_kept_with_the_sign_have_every_later_run_alike_just_when_that_one_answer_agrees_on_what_they_hold

set_option autoImplicit false

namespace Astra.KnockAfterKeeper316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132 Seeker.Sheet222

open Seeker.Meet317 (Local Lead see wireAt runAt)

open Astra.ExchangeMates316 Astra.SumDetector316 Astra.SumKeeper316

abbrev Count := Fin 4

def rotate (n : Count) (a : Signs) := (spin^[n.val]) a

def compatible (extra : Bool) (r s : Count) : Bool :=
  !extra || decide (r.val % 2 = s.val % 2)

def bit (extra : Bool) (a b : Signs) (j : Fin 18) : Bool :=
  outbit extra j (fromSigns a b) (flag a b)

/-- Read an interior, complement a bit, or compare two bits. -/
inductive Gate where
  | pin (j : Fin 18)
  | inv (g : Gate)
  | same (g h : Gate)

def Gate.eval (v : Fin 18 → Bool) : Gate → Bool
  | .pin j => v j
  | .inv g => !(g.eval v)
  | .same g h => decide (g.eval v = h.eval v)

def Gate.expr : Gate → Expr
  | .pin j => .var (2+j.val)
  | .inv g => .cross g.expr
  | .same g h => eqSign g.expr h.expr

def xorGate (g h : Gate) : Gate := .inv (.same g h)

/-- Source heading cell for one forward quarter turn of the delivered heading. -/
def prev : Fin 4 → Fin 4 := ![3,2,0,1]

def lateTag (r s : Count) : Gate :=
  let old := Gate.pin 16
  let imag := xorGate (.pin 2) (.pin 3)
  let tag := if r.val % 2 = 1 then xorGate old imag else old
  if decide (2 ≤ r.val) != decide (2 ≤ s.val) then .inv tag else tag

def gate (extra : Bool) (r s : Count) (j : Fin 18) : Gate :=
  if extra && decide (j.val=16) then lateTag r s else
  if extra && decide (j.val=17) then .inv (lateTag r s) else
  let old := (prev^[(r.val+s.val)%4]) ⟨j.val%4, Nat.mod_lt _ (by decide)⟩
  .pin ⟨old.val,by omega⟩

def wire (extra : Bool) (r s : Count) : Lead :=
  (fun _ => .cross .blank, fun j => (gate extra r s j).expr)

end Astra.KnockAfterKeeper316

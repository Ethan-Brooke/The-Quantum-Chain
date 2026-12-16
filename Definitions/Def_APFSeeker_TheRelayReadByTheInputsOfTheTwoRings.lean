/-
APF Foundation Ledger — private research, Seeker 197
name: APFSeeker_TheRelayReadByTheInputsOfTheTwoRings
title: The relay controls the existing input cells through one fixed wire
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 196, the original ring tick, the two-bank reading, Paper 6 SideOpen and Sib Part 10.
statement: The relay controls the existing input cells through one fixed wire. Original supplied receiver and chosen mark wiring only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_trial_serves_and_presents_both_relay_members_at_three_keys
import Theorems.Thm_APFSeeker_the_double_display_and_the_settled_rings_are_mutually_accessible_in_the_same_budget
import Definitions.Def_APFSeeker_SharedWordsFromRelativeRead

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

/-- The numerical specification, never inspected by the executing word. -/
def lit (u : Bool) (q : Num4) : Bool :=
  if u then (q.r != 0 || q.x != 0) else (q.y != 0 || q.z != 0)

def next (p : Fin 4) (u : Bool) : Fin 4 := if u then p+1 else p

def target (a : Pair) (q : Num4) : Pair :=
  (next a.1 (lit true q), next (a.2+1) (lit false q))

def cycle (a : Pair) : Pair := target a (relay (vector a))

/-- Each heading compares its two real signs and its two imaginary signs.
The two listed addresses precede the interior, hence the offset of two. -/
def gate (u : Bool) : Expr :=
  if u then .beside (eqE (.var 6) (.var 5)) (eqE (.var 10) (.var 9))
  else .beside (eqE (.var 15) (.var 14)) (eqE (.var 19) (.var 18))

/-- Set each new drive to the exclusive OR of the old input and the opening of its heading.
All other cells follow the recovery of the stored pair. -/
def loadWire : Wire twoModulators.dims :=
  (recoverWire.1,fun j =>
    if j.val = 0 then .cross (eqE (.var 2) (gate true))
    else if j.val = 9 then .cross (eqE (.var 11) (gate false))
    else recoverWire.2 j)

def loadWord : LocalWord := .single (.marks (0,0) (.wire twoModulators loadWire))

def loaded (s : Room) : Room :=
  (s.1,runWire twoModulators.dims loadWire s.2)

def four (k : Fin 2) : LocalWord :=
  (Split150.tail k).append (Split150.tail k)

def advance (k : Fin 2) (s : Room) : Room :=
  act (tick k) (act (tick k) (act (tick k) (act (tick k) s)))

def respond : LocalWord := (loadWord.append (four 0)).append (four 1)

def response (s : Room) : Room := advance 1 (advance 0 (loaded s))

def lap : LocalWord := present.append respond

def endRoom (s : Room) : Room := response (bank s)

open Seeker.Cells151 (readCell)
open Seeker.Relay196 (recoverWord)

def toggle (x d : Bool) : Bool := !(x == d)

/-- Report weights of the two headings using the original Paper 6 components. -/
def weights (v : Num4) : ℤ × ℤ := (weight (partOn true v),weight (partOn false v))

def measured (s : Room) : ℤ × ℤ := weights (famSum (members (bank s)))

/-- A preparation internal to the receiver. The first ring is left intact. -/
def duplicate (j : Relay196.Line) : Relay196.Line :=
  ⟨j.val % 9, Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 9)) (by decide)⟩

def pairedStart (s : Room) : Room := Relay196.moved duplicate s

def samePhase (w : LocalWord) : LocalWord := w.append (Relay196.send duplicate)

/-- The nth prefix always extends the actual preceding prefix. -/
def repeatWord (w : LocalWord) : ℕ → LocalWord
  | 0 => w
  | n+1 => (repeatWord w n).append lap

/-- Leave both drives untouched during the restoration, with identical ticks. -/
def bypass : LocalWord := present.append ((recoverWord.append (four 0)).append (four 1))

def bypassRoom (s : Room) : Room := advance 1 (advance 0 (reopened (bank s)))

def contact (k : Fin 2) : Cells151.Cell := .inr (if k = 0 then 0 else 9)

def drive (a : Pair) (k : Fin 2) : Bool := input (if k = 0 then a.1 else a.2)

def readAfter (v : LocalWord) (k : Fin 2) : LocalWord := v.append (readCell (contact k))

def answer (C : NNReal) (hr : Respects C) (b : Bool) (v : LocalWord)
    (t : Room) (k : Fin 2) (x : Bool) : Prop :=
  (InClass C gTwo (launch b) ⟨gTwo,readAfter v k⟩ ↔ x = true) ∧
  (x = true → Complete C hr b (readAfter v k) t) ∧ charge (readAfter v k) = keys

def aligned (a : Pair) : Prop := a.2+1 = a.1

def firstOnly (s : Room) : Prop :=
  SideOpen true (famSum (members (bank s))) ∧ ¬SideOpen false (famSum (members (bank s)))

def secondOnly (s : Room) : Prop :=
  ¬SideOpen true (famSum (members (bank s))) ∧ SideOpen false (famSum (members (bank s)))

end Seeker.Drive197

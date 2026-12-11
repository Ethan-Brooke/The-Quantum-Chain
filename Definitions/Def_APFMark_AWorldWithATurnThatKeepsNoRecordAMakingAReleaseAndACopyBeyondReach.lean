/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_AWorldWithATurnThatKeepsNoRecordAMakingAReleaseAndACopyBeyondReach
title: A world with a turn that keeps no record, a making, a release and a copy beyond reach: the place's two signs, the records kept, the records copied beyond reach, the four kinds of step and their bills
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 18:33 Pacific time: "Check in with sub and proceed", after his
 ruling of 18:32 ("Yes") that a record can be released and taken again, the release is a change of what is
 recorded so it pays its own cost, and a record copied beyond reach is never released. Work item W1 of
 Sib's plan of 17:16, first step. A direction. No ruling.
status: SUPPLIED definitions, small on purpose. The turn is the modulator's quarter turn on the two signs
 (pass 207's reading). A making takes a record not yet kept; a release gives up a record kept and not
 copied beyond reach; a copy beyond reach marks a kept record as copied. Each of the last three bills one
 unit; the turn bills nought. This is NOT the foundation's word data, and the declared forms are not
 checked of it.
statement: St; turn; Move; step; run; bill; billOf; nMake; nRelease; nCopy; heldCount; farCount.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace APFMark.Release

/-- A state: the place's two signs, which records are kept, and which are copied beyond reach. -/
structure St (R : Type) where
  held : Bool × Bool
  kept : R → Bool
  far : R → Bool

/-- The quarter turn of the two signs. -/
def turn : Bool × Bool → Bool × Bool := fun p => (!p.2, p.1)

/-- The four kinds of step. -/
inductive Move (R : Type) where
  | turn : Move R
  | make : R → Move R
  | release : R → Move R
  | copyOut : R → Move R

variable {R : Type} [DecidableEq R]

/-- One step, where it can be taken. -/
def step (x : St R) : Move R → Option (St R)
  | .turn => some ⟨turn x.held, x.kept, x.far⟩
  | .make r => if x.kept r = false then some ⟨x.held, Function.update x.kept r true, x.far⟩ else none
  | .release r =>
      if x.kept r = true ∧ x.far r = false then some ⟨x.held, Function.update x.kept r false, x.far⟩
      else none
  | .copyOut r =>
      if x.kept r = true ∧ x.far r = false then some ⟨x.held, x.kept, Function.update x.far r true⟩
      else none

/-- A word of steps, run from a state, where every step can be taken. -/
def run : St R → List (Move R) → Option (St R)
  | x, [] => some x
  | x, m :: ms => (step x m).bind (fun y => run y ms)

/-- The bill of a step: nought for the turn, one unit for each of the others. -/
def bill : Move R → Nat
  | .turn => 0
  | _ => 1

def billOf (w : List (Move R)) : Nat := (w.map bill).sum

def nMake (w : List (Move R)) : Nat := w.countP (fun m => match m with | .make _ => true | _ => false)
def nRelease (w : List (Move R)) : Nat :=
  w.countP (fun m => match m with | .release _ => true | _ => false)
def nCopy (w : List (Move R)) : Nat :=
  w.countP (fun m => match m with | .copyOut _ => true | _ => false)

/-- The holding ledger: how many records are kept, each once. -/
def heldCount [Fintype R] (x : St R) : ℤ := ∑ r, if x.kept r = true then 1 else 0

/-- How many records are copied beyond reach. -/
def farCount [Fintype R] (x : St R) : ℤ := ∑ r, if x.far r = true then 1 else 0

end APFMark.Release

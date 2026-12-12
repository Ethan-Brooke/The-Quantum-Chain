/-
APF Foundation Ledger — definition candidate, 2026-12-10.
name: APFSeeker_TheTwoKnockScopeAndTheOuterFormObserver
title: Raw double-knock states and the formal observer of a blank outer constructor
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Double106 and NoPeel106 in the original room.
status: Scope statement on the supplied original world of trial 091.
statement: The control pair differs only in the raw cell-zero expression. These observers compare syntax.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoKnockTrialAndItsOriginalServingCuts
import Definitions.Def_APFSeeker_SharedWordsFromDispatchGuard
import Definitions.Def_APFSeeker_SharedWordsFromContactGate
import Definitions.Def_APFSeeker_SharedWordsFromTurnWriter

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open APFMark.Inside LawsOfForm
open Seeker.Dispatch (Room)
open Seeker.Contact (Memory)
namespace Seeker.Double106
/-- Height follows through the unary constructor and distinguishes its iterations. -/
def height : Form → ℕ
  | .blank => 0
  | .cross f => height f + 1
  | .beside _ _ => 0
/-- This input deliberately uses an arbitrary (potentially unsettled) original ring. -/
def ringExample : Memory := (fun _ => .blank,fun i => if i = 2 then marked else .blank)
end Seeker.Double106
namespace Seeker.NoPeel106
/-- Tests the literal outer constructor, including the distinction between
    blank and two adjacent blanks. This is a proof observer, not a native read. -/
def outerBlank : Form → Bool
  | .blank => true
  | _ => false

def sameOuter {d : Nat × Nat} (a b : APFMark.Listed.St d) : Prop :=
  (∀ i, outerBlank (a.1 i) = outerBlank (b.1 i)) ∧
  (∀ j, outerBlank (a.2 j) = outerBlank (b.2 j))
def sample (g : TiedGrid.St) (other : Bool) : Room :=
  (g,(fun _ => Form.blank, fun j =>
    if other = true ∧ j = 0 then Form.beside .blank .blank else .blank))

def hit (x : Room) := act knock (act knock x)
def restores (w : Word Fr gTwo gTwo) (x : Room) : Prop :=
  ∃ z : Room, Executes step w (hit x) z ∧ z.2 = x.2
end Seeker.NoPeel106

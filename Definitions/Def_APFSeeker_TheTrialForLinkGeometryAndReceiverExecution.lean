/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheTrialForLinkGeometryAndReceiverExecution
title: Trial in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Trial142.lean and its original source and build records.
statement: The last first-way tick realigns the clock after the recorded test.
-/
import Theorems.Thm_APFSeeker_the_native_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Trial142

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Domain089 (afterService89)

open Seeker.Pair083 (named83)

open Seeker.TrialField140 (liftRoom)

open Seeker.Dispatch (keys)

open Seeker.Return (satisfies)

def clock : Nat → Fin 3
  | 0 => 0
  | n+1 => clock n + 1

def context (n : Nat) : Ctx := ((clock n,0),gTwo.2)

def tick (n : Nat) : Fr (context n) (context (n+1)) := .grid _ (.tick1 _)

def flight : (n : Nat) → Word Fr gTwo (context n)
  | 0 => .nil _
  | n+1 => (flight n).append (.single (tick n))

def reached : (n : Nat) → StQ gTwo → StQ (context n)
  | 0,x => x
  | n+1,x => actQO (tick n) (reached n x)

noncomputable def served (k : Fin 2) := Knock132.after k (afterService89 named83)

def probe : V3 := ⟨0,-5,-5⟩

def entry := TiedGrid.wayRec true (context 20).1 probe true

def address : Rec gTwo := Sum.inl entry

def make : Fr (context 20) (context 20) := .grid _ (.mk _ true probe true)

def read : Fr (context 20) (context 20) := .grid _ (.rd _ true probe true)

/-- The last first-way tick realigns the clock after the recorded test. -/
def acquire : Word Fr (context 20) gTwo :=
  .cons make (.cons read (.single (tick 20)))

def experiment : Word Fr gTwo gTwo := (flight 20).append acquire

def full (k : Fin 2) : Word Fr gTwo gTwo := (Knock132.wholeWord k).append experiment

def terminal (x : StQ (context 20)) : StQ gTwo := actQO (tick 20) (actQO make x)

noncomputable def output (L : LinksQ) (k : Fin 2) := terminal (reached 20 (liftRoom L (served k)))

end Seeker.Trial142

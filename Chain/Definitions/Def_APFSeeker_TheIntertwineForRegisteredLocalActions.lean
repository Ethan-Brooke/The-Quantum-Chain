/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheIntertwineForRegisteredLocalActions
title: Intertwine in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, Intertwine146.lean and its original source and build records.
statement: Defines intertwine data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_address_statements_for_registered_local_actions
import Theorems.Thm_APFSeeker_the_split_trial_statements_for_registered_local_actions
import Theorems.Thm_APFSeeker_the_split_keys_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.TwoHomes145 (remote)

open Seeker.Split146 (endpoint leftPacket rightPacket whereAt spent)

open Seeker.Address146 (move)

open Seeker.HomeMove146 (out)

open Seeker.FieldLap130 (singleLap)

namespace Seeker.Intertwine146

def word : List Bool → Word Fr gTwo gTwo
  | [] => .nil _
  | a :: as => (move (whereAt a) a).append (word as)

def finish : List Bool → Room → Room
  | [], s => s
  | a :: as, s => finish as (out a s)

def factors : List Bool → (V3 → Num4) → (V3 → Num4) → (V3 → Num4) × (V3 → Num4)
  | [], u, v => (u,v)
  | true :: as, u, v => factors as (singleLap u) v
  | false :: as, u, v => factors as u (singleLap v)

def history (first : Bool) (as : List Bool) := (Split146.history first).append (word as)

end Seeker.Intertwine146

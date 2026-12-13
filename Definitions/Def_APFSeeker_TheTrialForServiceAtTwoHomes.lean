/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 145
name: APFSeeker_TheTrialForServiceAtTwoHomes
title: Trial in the service at two homes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 145, Trial145.lean and its original source and build records.
statement: Defines trial data for service at two homes, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_owner_trial_statements_for_original_field_and_joint_readings

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TicksBeforePair (site)

open APFOccupant.TwoOccupants (Joint knockA knockB knocks_square_to_minus_and_commute)

open Seeker.Dispatch (Room keys)

open Seeker.Match128 (finished)

open Seeker.Pair083 (named83)

open Seeker.Probe131 (returned)

open Seeker.FieldLap130 (afterLap lap)

open Seeker.Return (satisfies settled)

open Seeker.OwnerTest141

namespace Seeker.Owner145

noncomputable def cut (b a d : Bool) : Room :=
  afterLap d (afterLap a (settled (finished b named83)))

def route (a d : Bool) := ((Match128.word.append Load084.sweep84).append (lap a)).append (lap d)

def farWord (a d : Bool) := (route a d).append probe

def homeWord (a d : Bool) := (route a d).append (writeServe site)

end Seeker.Owner145

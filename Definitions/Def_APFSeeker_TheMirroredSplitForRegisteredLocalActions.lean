/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheMirroredSplitForRegisteredLocalActions
title: Mirrored split in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, MirroredSplit146.lean and its original source and build records.
statement: Defines mirrored split data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_negation_statements_for_registered_local_actions
import Theorems.Thm_APFSeeker_the_split_trial_statements_for_registered_local_actions
import Theorems.Thm_APFSeeker_the_split_keys_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.TwoHomes145 (remote extra closed checked)

open Seeker.Return (cls)

namespace Seeker.Exchange146

def split (first : Bool) : Word Fr gTwo gTwo :=
  Split146.flight.append ((Split146.get first).append (Split146.get (!first)))

def mirrorEnd (m : Seeker.Contact.Memory) : Room := @neg gTwo (room (Split146.endpoint m))

def mirrorHistory (first : Bool) : Word Fr gTwo gTwo := checked.append (word (split first))

noncomputable def mirrorSpent := Split146.spent.map embed

end Seeker.Exchange146

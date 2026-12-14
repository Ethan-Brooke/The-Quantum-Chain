/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheSourceBillForRegisteredLocalActions
title: Source bill in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SourceBill146.lean and its original source and build records.
statement: Defines source bill data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_source_cut_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Return (cls)

open Seeker.TwoHomes145 (remote closed checked extra)

namespace Seeker.SourceCut146

def wayKey (w : Bool) (p : V3) (s : Bool) : Rec gTwo := .inl (TiedGrid.wayRec w (0,0) p s)

noncomputable def used (w : Bool) (p q : V3) (s t : Bool) : Finset (Rec gTwo) :=
  insert (wayKey (!w) q t) (insert (wayKey w p s) (insert extra keys))

def history (w : Bool) (p q : V3) (s t : Bool) := checked.append (pairWord w p q s t)

def doneRoom (m : Seeker.Contact.Memory) (w : Bool) (p q : V3) (s t : Bool) :=
  response (!w) q t (response w p s (closed m))

end Seeker.SourceCut146

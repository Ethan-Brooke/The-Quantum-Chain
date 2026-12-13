/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheOwnerLabelsForRegisteredLocalActions
title: Owner labels in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, OwnerLabels146.lean and its original source and build records.
statement: Profile of all typed continuation admission questions from the original context.
-/
import Theorems.Thm_APFSeeker_the_trial_exchange_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge)

open Seeker.TwoHomes145 (remote closed checked)

namespace Seeker.Exchange146

/-- Profile of all typed continuation admission questions from the original context. -/
abbrev Profile := WordFrom Fr gTwo → Prop

def other (w : WordFrom Fr gTwo) : WordFrom Fr gTwo := ⟨cx w.1,word w.2⟩

def exchangeProfile (p : Profile) : Profile := fun w => p (other w)

def jointProfile (C : NNReal) (b : Bool) (m : Seeker.Contact.Memory) : Profile :=
  fun w => InClass C gTwo (FirstPairRecord.start site b m) ⟨w.1,checked.append w.2⟩

end Seeker.Exchange146

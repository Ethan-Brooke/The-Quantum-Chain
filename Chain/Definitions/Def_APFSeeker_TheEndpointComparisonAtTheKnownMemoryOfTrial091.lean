/-
APF Foundation Ledger — theorem packet for the existing trial.
name: APFSeeker_TheEndpointComparisonAtTheKnownMemoryOfTrial091
title: The comparison at each reached endpoint of trial 091
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 107 and the typed end of record 161, version 2.
status: Restatement in the original context of record 161.
statement: Compare the full retained book and raw marks, the original continuation profile and execution of each typed word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_SharedWordsFromContinued91

set_option autoImplicit false

open APFPaper1.Continuation APFOne
open Seeker.Dispatch (Room)
open Seeker.Lineage091 (keptData91)

namespace Seeker.Record161

/-- The book and complete raw marks agree, as do budgeted profiles and all typed executions. -/
abbrev sameEndpoint (C : NNReal) (a b : Room) : Prop :=
  keptData91 a = keptData91 b ∧ InClass C gTwo a = InClass C gTwo b ∧
  ∀ w : WordFrom Fr gTwo, (∃ z, Executes step w.2 a z) ↔ ∃ z, Executes step w.2 b z

end Seeker.Record161

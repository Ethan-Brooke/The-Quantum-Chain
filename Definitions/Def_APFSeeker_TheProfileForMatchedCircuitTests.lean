/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 151
name: APFSeeker_TheProfileForMatchedCircuitTests
title: Profile in the matched circuit tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 151, Profile151.lean and its original source and build records.
statement: Evaluation on the actual B01 quotient uses exactly its native word type.
-/
import Theorems.Thm_APFSeeker_the_recognition_statements_for_modulator_identification

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord launch)

open Seeker.Recognition150 (test SameWires)

namespace Seeker.Profile151

/-- Evaluation on the actual B01 quotient uses exactly its native word type. -/
def answer {X P : Type*} (profile : X → P → Prop) (p : P) :
    APFB01.PhysicalState profile → Prop :=
  Quot.lift (fun x => profile x p) (fun _ _ e => congrFun e p)

end Seeker.Profile151

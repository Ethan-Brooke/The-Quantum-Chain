/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 153
name: APFSeeker_the_source_statements_for_matched_flights_and_remote_reception
title: Source in the matched flights and remote reception
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 153, Source153.lean and its original source and build records.
statement: Establishes source results for matched flights and remote reception, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheSourceForMatchedFlightsAndRemoteReception

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne

open APFOne.OccupiedFlight (charge)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

namespace Seeker.Source153

theorem offerIff (n : Fin 4) (p : Prepare150.atPhase 0 (Trial152.sourceEnd n) 0)
    (t k : Bool) (z : Room) :
    Executes step (offer k) (Signal152.before n t) z ↔ k = t ∧ z = Signal152.before n t := by
  let i : Fin 8 := if k then 1 else 0
  have source : value ((Signal152.before n t).2.2 (Timed150.j 0 i)) =
      Interface149.eight (Signal152.phase t) i :=
    (congrArg value (Signal152.copies (Signal152.before n t) i)).symm.trans
      (Signal152.detectedAt n p t i)
  have matched : Interface149.eight (Signal152.phase t) i = true ↔ k = t := by
    cases t <;> cases k <;> decide
  change Executes step (Tap150.test (Timed150.j 0 i)) (Signal152.before n t) z ↔ _
  rw [Tap150.runIff, source, matched]

theorem cost (k : Bool) : charge (offer k) ⊆ keys := Tap150.cost _

end Seeker.Source153

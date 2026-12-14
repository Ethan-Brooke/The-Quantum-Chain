/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 145
name: APFSeeker_the_field_statements_for_service_at_two_homes
title: Field in the service at two homes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 145, Field145.lean and its original source and build records.
statement: Establishes field results for service at two homes, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheFieldForServiceAtTwoHomes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open Seeker.OwnerTest141 (dest probe runIff)

open Seeker.Owner145

open Seeker.Fibers145

open Seeker.Pair083 (named83)

namespace Seeker.Field145

private theorem farMixed (b : Bool) :
    ¬ TwoWaysGrid.openAt true dest true (cut b true false).1.2 := by
  rw [sameGrid]
  rintro ⟨q,found⟩
  have ran := (executes_append step (FieldLap130.lap true) (FieldLap130.lap false)
    (Match128.finished b named83) (Probe131.returned b true false)).2
    ⟨_,FieldLap130.run true _,FieldLap130.run false _⟩
  have bound := Travel131.propagated true _ ran 0 (Travel131.atSource b true named83)
  have zero := bound dest q (by change (3 : ℤ) < 6; decide)
  change TwoWays.firstOpen true ((Probe131.returned b true false).1.2 dest q) at found
  rw [zero] at found
  exact found rfl

theorem reads (b : Bool) (p : Fin 3) (far : Bool) :
    fieldReads (cut b (laps p).1 (laps p).2).1.2 far ↔ chart p far = true := by
  cases far
  · change runs (writer site) (cut b (laps p).1 (laps p).2) ↔ _
    rw [homeGate]
    fin_cases p <;> decide
  · fin_cases p
    · exact iff_of_true (by
        obtain ⟨z,ran⟩ := (OwnerTrial141.accepts b true).mpr rfl
        exact ((runIff _ z).mp ran).1) rfl
    · exact iff_of_false (farMixed b) (by decide)
    · apply iff_of_false _ (by decide)
      intro opened
      have ran := (runIff _ _).mpr ⟨opened,rfl⟩
      exact Bool.noConfusion ((OwnerTrial141.accepts b false).mp ⟨_,ran⟩)

theorem fieldSuffices (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (p : Fin 3) (far : Bool) :
    InClass C gTwo (FirstPairRecord.start site b named83) ⟨gTwo,offered p far⟩ ↔
      fieldReads (cut b (laps p).1 (laps p).2).1.2 far ∧ (if far then 5 else 4) ≤ cap C gTwo := by
  rw [reads,paid C hc hr]

end Seeker.Field145

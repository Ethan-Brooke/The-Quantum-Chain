/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 145
name: APFSeeker_the_records_statements_for_service_at_two_homes
title: Records in the service at two homes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 145, Records145.lean and its original source and build records.
statement: The complete original book and the literal raw two-modulator memory agree on all arms.
-/
import Theorems.Thm_APFSeeker_the_fibers_statements_for_service_at_two_homes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOccupant.TwoOccupants (Joint knockA knockB oneI oneI_agrees knocks_square_to_minus_and_commute)

open Seeker.Pair083 (named83)

open Seeker.Owner145

namespace Seeker.Fibers145

private theorem lapKeeps (a : Bool) (r : Dispatch.Room) :
    Lineage091.keptData91 (FieldLap130.afterLap a r) = Lineage091.keptData91 r := by
  cases a <;> rfl

/-- The complete original book and the literal raw two-modulator memory agree on all arms. -/
theorem sameKept (b a d : Bool) :
    Lineage091.keptData91 (cut b a d) =
      Lineage091.keptData91 (Return.settled (Match128.finished b named83)) := by
  exact (lapKeeps d _).trans (lapKeeps a _)

theorem noKeptSupplement (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (five : 5 ≤ cap C gTwo) (b : Bool) (z : GaussianInt) :
    ¬ ∃ read : Joint → _ → Bool → Prop, ∀ p f,
      read (endpoint p z) (Lineage091.keptData91 (cut b (laps p).1 (laps p).2)) f ↔
        InClass C gTwo (FirstPairRecord.start site b named83) ⟨gTwo,offered p f⟩ := by
  rintro ⟨read,faithful⟩
  have inj := labelInjective C hc hr five b z
    (fun p => Lineage091.keptData91 (cut b (laps p).1 (laps p).2)) read faithful
  have e : (0 : Fin 3) = 2 := inj ((sameKept b _ _).trans (sameKept b _ _).symm)
  exact (by decide : (0 : Fin 3) ≠ 2) e

end Seeker.Fibers145

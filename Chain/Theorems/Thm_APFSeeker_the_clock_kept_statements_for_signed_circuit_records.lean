/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_the_clock_kept_statements_for_signed_circuit_records
title: Clock kept in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, ClockKept140.lean and its original source and build records.
statement: Establishes clock kept results for signed circuit records, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_clock_wire_statements_for_signed_circuit_records

set_option autoImplicit false

namespace Seeker.ClockBill140

open LawsOfForm APFPaper1.Continuation APFOne APFOne.TurnWriter

open APFMark.Inside

open APFOne.TicksBeforePair (site)

open APFOne.FirstPairRecord (start)

open APFOne.OccupiedFlight (charge charge_append)

open APFPaper5.K1.SideAndRing (held)

open Seeker.ClockWire140 Seeker.HeldClock140

open Seeker.Domain089 (afterService89 serveThenSettle89 context89)

open Seeker.Return (cls satisfies)

open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)

open Seeker.Pair083 (named83)

open Seeker.Dispatch (keys)

open Seeker.Price086 (bill86)

theorem emptyCharge (k : Fin 2) : charge (move k) = ∅ := by
  have e (v : APFMark.Inside.St twoModulators) (i : Fin 2) :
      sideAt _ twoModulators.content i (runWire _ (wire k) v) =
        sideAt _ twoModulators.content i v := by fin_cases k <;> fin_cases i <;> rfl
  have off : APFMark.Words.keptFrag twoModulators _ _ (.wire twoModulators (wire k)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i mem
    obtain ⟨v,changed⟩ := (APFMark.Words.what_a_wire_keeps _ _ _).mp mem
    exact changed (e v i)
  change (APFMark.Words.keptFrag twoModulators _ _ (.wire twoModulators (wire k))).map (inrE gTwo) ∪ ∅ = ∅
  rw [off,Finset.map_empty,Finset.empty_union]

end Seeker.ClockBill140

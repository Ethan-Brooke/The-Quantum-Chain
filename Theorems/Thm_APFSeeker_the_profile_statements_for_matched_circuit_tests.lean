/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 151
name: APFSeeker_the_profile_statements_for_matched_circuit_tests
title: Profile in the matched circuit tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 151, Profile151.lean and its original source and build records.
statement: One original preparation length and one dictionary of proposed words serve the entire class, before any representative or drawing is selected.
-/
import Definitions.Def_APFSeeker_TheProfileForMatchedCircuitTests

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord launch)

open Seeker.Recognition150 (test SameWires)

namespace Seeker.Profile151

theorem admissible {C : NNReal} {x y : Room} (h : Return.cls C x = Return.cls C y)
    (w : APFPaper1.Continuation.WordFrom Fr gTwo) :
    InClass C gTwo x w ↔ InClass C gTwo y w :=
  Iff.of_eq (congrArg (answer (InClass C gTwo) w) h)

/-- The same prefix was spent on both runs. A suffix can be used only under
the original combined capacity bound. Its endpoint is allowed to depend on the run. -/
theorem spent {C : NNReal} {x y s t : Room} (same : Return.cls C x = Return.cls C y)
    (p : LocalWord) (left : Executes step p x s) (right : Executes step p y t)
    {g : Ctx} (u : Word Fr gTwo g) :
    ((∃ a, Executes step u s a) ∧ calibration gTwo (charge p ∪ charge u) ≤ cap C gTwo) ↔
    ((∃ a, Executes step u t a) ∧ calibration gTwo (charge p ∪ charge u) ≤ cap C gTwo) := by
  rw [← Close124.fitsAfter C p left,← Close124.fitsAfter C p right]
  exact admissible same _

/-- One original preparation length and one dictionary of proposed words serve
the entire class, before any representative or drawing is selected. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    HeldGrid138.OriginalRun C hr b k ∧ ∃ n : Fin 4,
    ∀ (y : Room), Return.cls C (launch b) = Return.cls C y → ∀ w : Identify150.Wiring,
      (InClass C gTwo y ⟨gTwo,test w k n⟩ ↔ SameWires w) ∧
      (SameWires w → ∃ t, Executes step (test w k n) y t ∧
        charge (test w k n) = keys ∧ (∀ ε : NNReal, Price086.bill86 ε (test w k n) = 3 * ε) ∧
        ∀ {g : Ctx} (u : Word Fr gTwo g),
          InClass C gTwo y ⟨g,(test w k n).append u⟩ ↔
          (∃ v, Executes step u t v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) := by
  obtain ⟨original,n,hp,all⟩ := Recognition150.named C hc hr b k
  refine ⟨original,n,?_⟩
  intro y h w
  have yes := (admissible h ⟨gTwo,test w k n⟩).symm.trans (all w).1
  refine ⟨yes,?_⟩
  intro good
  obtain ⟨z,hz⟩ := (yes.mpr good).1
  obtain ⟨_,_,_,cost,bill,_⟩ := ((all w).2 good).1
  exact ⟨z,hz,cost,bill,fun u => by rw [Close124.fitsAfter C _ hz,cost]⟩

end Seeker.Profile151

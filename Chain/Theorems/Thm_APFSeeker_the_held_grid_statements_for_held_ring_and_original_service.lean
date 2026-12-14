/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 138
name: APFSeeker_the_held_grid_statements_for_held_ring_and_original_service
title: Held grid in the held ring and original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 138, HeldGrid138.lean and its original source and build records.
statement: No memory of this singleton family directly supplies a single-heading calibration vector, since even the opposite counted ring has a nonzero reading.
-/
import Definitions.Def_APFSeeker_TheHeldGridForHeldRingAndOriginalService

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge)

open APFPaper5.K1.SideAndRing (held)

open APFOccupant.RingWords APFOccupant.AnyRings

open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)

open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Return (cls satisfies)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 (after nativeWord wholeWord)

namespace Seeker.HeldGrid138

/-- A receiver state that supplies this reading through a fixed decoder must change
across the selected knock. This is a necessary condition on a proposed coupling. -/
theorem mustDistinguish {S : Type*} (k : Fin 2) (s : Room) (h : held (context89 s.2 k))
    (state : Room → S) (readValue : S → ℂ)
    (before : readValue (state s) = ringValue k s)
    (later : readValue (state (after k s)) = ringValue k (after k s)) :
    state (after k s) ≠ state s := by
  intro same
  exact Knock132.chosen_changes k s.2 h (later.symm.trans ((congrArg readValue same).trans before))

/-- Grid here includes its literal field and book. Arbitrary functions of both
cannot supply this selected reading at both ends of the same knock. -/
theorem noGridDecoder (k : Fin 2) (s : Room) (h : held (context89 s.2 k)) :
    ¬ ∃ d : APFPaper6.TiedGrid.St → ℂ,
      d s.1 = ringValue k s ∧ d (after k s).1 = ringValue k (after k s) := by
  rintro ⟨d, before, later⟩
  exact mustDistinguish k s h (fun x => x.1) d before later rfl

/-- The raw memory actually supplies the chosen value at both endpoints. -/
theorem memoryWitness (k : Fin 2) (s : Room) (h : held (context89 s.2 k)) :
    (after k s).2 ≠ s.2 ∧
    ringValue k (after k s) = Complex.I * ringValue k s ∧
    (∀ j : Fin 2, j ≠ k → ringValue j (after k s) = ringValue j s) := by
  refine ⟨mustDistinguish k s h (fun x => x.2)
    (fun m => toCN (numN (tallyN (family89 m))) k) rfl rfl, ?_⟩
  exact Knock132.coordinates k s.2 h

/-- No memory of this singleton family directly supplies a single-heading
calibration vector, since even the opposite counted ring has a nonzero reading. -/
theorem noSilentCoordinate (s : Room) (j : Fin 2) : ringValue j s ≠ 0 :=
  Knock132.number_ne_zero j s.2

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    let s := afterService89 named83
    OriginalRun C hr b k ∧
    (¬ ∃ d : APFPaper6.TiedGrid.St → ℂ,
       d s.1 = ringValue k s ∧ d (after k s).1 = ringValue k (after k s)) ∧
    (after k s).2 ≠ s.2 := by
  intro s
  have run : OriginalRun C hr b k := Knock132.named C hc hr b k
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,both,_⟩ := Knock132.named C hc hr b k
  exact ⟨run, noGridDecoder k s (both k), (memoryWitness k s (both k)).1⟩

end Seeker.HeldGrid138

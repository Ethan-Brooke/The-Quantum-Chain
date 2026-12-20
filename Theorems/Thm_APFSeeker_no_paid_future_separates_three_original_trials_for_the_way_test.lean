/-
APF Foundation Ledger — private research, Seeker 306
name: APFSeeker_no_paid_future_separates_three_original_trials_for_the_way_test
title: The actual whole receiver, including its full prefix bill, merges the three calibration histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, R154/159/202, B01, B06, master c6070f7 rows 610–612 and 2279.
statement: The actual whole receiver, including its full prefix bill, merges the three calibration histories. This tests permutations on the two-ring ways at the selected original receiver. No general realization or classification of native holds is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ThreeJointReadingsOfPermutedWaysOnTheOriginalReceiver

set_option autoImplicit false

namespace Seeker.Joint306
open APFPaper1.Continuation APFOne APFOne.OccupiedFlight
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Ports094 (signs94)
open Seeker.Groups097 (entry97 group97 family97)
open Seeker.Kin097 (testedAt97)
open Seeker.Dispatch (keys Room)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97)
open Seeker.HeldEnd097 (sourceFamily97 reading97)
open Seeker.Builder515 (rep97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

theorem sameTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (m : Memory) (y z : D) :
    flatFinish (packed97 north y) = flatFinish (packed97 north z) ∧
    (∀ w, testAt C b m north y w ↔ testAt C b m north z w) := by
  have eq : packed97 north y = packed97 north z := by rfl
  refine ⟨congrArg flatFinish eq,?_⟩
  rintro ⟨h,w⟩
  unfold testAt
  dsimp only
  rw [PhysicalCarry097.fullPrefixAdmission C hc hr,PhysicalCarry097.fullPrefixAdmission C hc hr,
    PhysicalCarry097.reachedRepresentative,PhysicalCarry097.reachedRepresentative,eq]

theorem fixedAnswer (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (m : Memory) (p : Move) (ok : observable C b m p) : three p := by
  have common (y z : D) : probe p y = probe p z := by
    by_contra bad
    obtain ⟨w,seen⟩ := ok north y north z bad
    exact seen ((sameTrial C hc hr b m y z).2 w)
  exact ⟨common _ _, common _ _⟩

theorem fromRoom (p : Move) (read : Room → Chart)
    (matched : ∀ y, read (flatFinish (packed97 north y)) = probe p y) : three p := by
  constructor
  · exact (matched east).symm.trans (matched north)
  · exact (matched north).symm.trans (matched west)

end Seeker.Joint306

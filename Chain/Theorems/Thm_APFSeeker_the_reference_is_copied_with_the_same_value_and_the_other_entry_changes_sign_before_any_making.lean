/-
APF Foundation Ledger — private research, Seeker 240
name: APFSeeker_the_reference_is_copied_with_the_same_value_and_the_other_entry_changes_sign_before_any_making
title: The two outputs of a single second way tick have one common entry and opposite signal entries
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original grid, Homes223 and Relative225.
statement: The two outputs of a single second way tick have one common entry and opposite signal entries. The native ticks and the detector offers are the specified continuations.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoUnfilteredHopsOfTheOriginalServedField

set_option autoImplicit false

namespace Seeker.Fork240

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFMark.Inside (twoModulators)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Price086 (bill86)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

theorem served (m : Memory) : (flatFinish m).1.2 = live := by
  change CornerScalar.field Derivation.zeroGain (onlyAtJ site site TwoWays.singlet) = _
  rw [← CornerScalar.localized]
  rfl

/-- No sign choice is present in the tick. Both samples refer to its same output field. -/
theorem sourceLaw (a b c d : ℤ) :
    split (seed a b c d) site (pos true) =
      (⟨-b,a,0,0⟩,⟨c,d,0,0⟩) ∧
    split (seed a b c d) site (pos false) =
      (⟨0,0,b,-a⟩,⟨0,0,c,d⟩) := by
  simp [split,seed,tickSecond,MarkGrid.tickField,MarkGrid.behind,MarkGrid.ahead,
    MarkWorld.relay,pos,site,onlyAtJ,raw,zeroJ]

theorem mixedLaw (a b c d : ℤ) :
    let F := mix (seed a b c d)
    F (pos true) (pos true) = (⟨-b-d,a+c,0,0⟩,⟨0,0,0,0⟩) ∧
    F (pos true) (pos false) = (⟨0,0,b-d,-a+c⟩,⟨0,0,0,0⟩) ∧
    F (pos false) (pos true) = (⟨0,0,0,0⟩,⟨-b+d,a-c,0,0⟩) ∧
    F (pos false) (pos false) = (⟨0,0,0,0⟩,⟨0,0,b+d,-a-c⟩) := by
  simp [mix,split,seed,tickFirst,tickSecond,TwoWaysGrid.swapJ,MarkGrid.tickField,
    MarkGrid.behind,MarkGrid.ahead,MarkWorld.relay,pos,site,onlyAtJ,raw,zeroJ]

theorem darkIff (a b c d : ℤ) :
    mix (seed a b c d) (pos true) (pos true) = zeroJ ↔ c = -a ∧ d = -b := by
  rw [(mixedLaw a b c d).1]
  simp [zeroJ]
  omega

theorem actual :
    mix live (pos true) (pos true) = zeroJ ∧
    mix live (pos false) (pos false) = zeroJ ∧
    mix live (pos true) (pos false) = (⟨0,0,-8,0⟩,⟨0,0,0,0⟩) ∧
    mix live (pos false) (pos true) = (⟨0,0,0,0⟩,⟨8,0,0,0⟩) := by
  decide +kernel

end Seeker.Fork240

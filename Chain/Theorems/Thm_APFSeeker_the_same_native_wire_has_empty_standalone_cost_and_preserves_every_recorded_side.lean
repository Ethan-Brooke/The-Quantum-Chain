/-
APF Foundation Ledger — private research, Seeker 220
name: APFSeeker_the_same_native_wire_has_empty_standalone_cost_and_preserves_every_recorded_side
title: The standalone pulse executes with an empty kept set and preserves both sides
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original two modulators, rows 1572 and 2279.
statement: The standalone pulse executes with an empty kept set and preserves both sides. The scope is the indicated typed action and observation family.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_AConditionalTurnOnTheHeldRingAndItsTwoOppositePairs

set_option autoImplicit false

namespace Seeker.Fiber220

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings Seeker.Held094
open Seeker.Domain089 (context89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)

theorem listed (m : Memory) : (change m).1 = m.1 := by
  funext i
  fin_cases i <;> rfl

theorem sides (m : Memory) (i : Fin 2) :
    sideAt twoModulators.dims twoModulators.content i (change m) =
    sideAt twoModulators.dims twoModulators.content i m := by
  fin_cases i
  · change (value (m.1 0) || !(value ((change m).2 0))) =
      (value (m.1 0) || !(value (m.2 0)))
    change (value (m.1 0) || !( !((!( !(!value (m.1 0) || value (m.2 4)) ||
      value (m.2 0))) || !(!!(!value (m.1 0) || value (m.2 4)) || !value (m.2 0))))) = _
    cases value (m.1 0) <;> cases value (m.2 4) <;> cases value (m.2 0) <;> rfl
  · rfl

theorem free : charge pulse = ∅ := by
  classical
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators switch)).map (inrE gTwo) ∪ ∅ = ∅
  rw [Finset.union_empty]
  have e : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators switch) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    rw [APFMark.Words.keptFrag] at hi
    obtain ⟨_,_,hi',z,ne⟩ := Finset.mem_filter.mp hi
    exact ne (sides z ⟨i.val,hi'⟩)
  rw [e, Finset.map_empty]

theorem executes (s : Room) : Executes step pulse s (s.1, change s.2) :=
  ⟨_, ⟨trivial,rfl⟩, rfl⟩

theorem secondFixed (m : Memory) : secondOf (change m) = secondOf m := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> rfl

end Seeker.Fiber220

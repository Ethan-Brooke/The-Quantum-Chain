/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_the_common_extra_laps_and_optional_home_make_never_add_a_fourth_address
title: The full launch from the source never spends outside the original three addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The full launch from the source never spends outside the original three addresses. Supplied original world and source. Both schedules use the original pair address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoMoreFirstWayLapsAtTheOriginalHome

set_option autoImplicit false

namespace Seeker.Home263

open APFPaper1.Continuation APFPaper6 APFOne
open APFPaper6.TurnRule3 (Num4 V3)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField onlyAtJ zeroJ tickFirst tickSecond swapJ madeFirstF)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (ready history seed)
open Seeker.Source241 (written)
open Seeker.Loader244 (inlet)
open Seeker.Past245 (W)
open Seeker.Origin248 (bottom)
open Seeker.Arrival255 (src loadField rightSource)
open Seeker.Start256 (savedBit watch pause atTime remaining)
open Seeker.Write259 (cleared heading toReset)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.Contact249 (packetAt)
open Seeker.Ancestry250 (gainFor)
open Seeker.Pair083 (named83)
open Seeker.Match128 (six)
open Seeker.Return (cls satisfies)

open Seeker.Write259 (key make toRecord)
open Seeker.Fork240 (fourKeys readout)

theorem form (m : Memory) (i use : Bool) :
    toStart m i use = ((toReset m i).append loops).append (earlyWord use) := by
  simp only [toStart,before,toReset,Word.append_assoc]

theorem loopRun (m : Memory) (i : Bool) :
    Executes step loops (cleared m i) (aim m i) ∧ charge loops = ∅ := by
  constructor
  · rw [loops,executes_append]
    refine ⟨_,?_,FieldLap130.run false (extend (cleared m i))⟩
    rw [executes_append]
    exact ⟨_,FieldLap130.run true _,FieldLap130.run true _⟩
  · rw [loops,charge_append,charge_append,FieldLap130.cost,FieldLap130.cost]
    simp

theorem old (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i use : Bool) :
    charge (toStart m i use) ⊆ keys := by
  have a : charge (toReset m i) ⊆ keys := by
    rw [← Write259.price C hc hr m i,toRecord,charge_append,charge_append,charge_append]
    exact Finset.Subset.trans Finset.subset_union_left
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
  have b : charge (earlyWord use) ⊆ keys := by
    cases use
    · exact Finset.empty_subset _
    · change charge make ⊆ keys
      rw [← Write259.price C hc hr m i,toRecord,charge_append]
      exact Finset.subset_union_right
  rw [form,charge_append,charge_append,(loopRun m i).2,Finset.union_empty]
  exact Finset.union_subset a b

theorem bill (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i use : Bool) :
    charge (route m i use) = keys ∧ charge (testRoute m i use) = fourKeys := by
  have a := old C hc hr m i use
  constructor
  · rw [route,charge_append,Coupling.cost.2.1,Finset.union_eq_right.mpr a]
  · rw [testRoute,charge_append,Fork240.probeCharge.1]
    exact Finset.union_eq_right.mpr (Finset.Subset.trans a (Finset.subset_insert _ _))

end Seeker.Home263

/-
APF Foundation Ledger — private research, Seeker 225
name: APFSeeker_a_flight_make_and_reread_of_one_column_has_exactly_one_address
title: The flight is free and the first way making and reread use one key
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, First224.
statement: The flight is free and the first way making and reread use one key. The choice of preparation is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoReturnsAndTheTwoPortsOfTheSharedFlight

set_option autoImplicit false

namespace Seeker.Relative225

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst madeFirstF)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (flight)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.First224 (cut early five)
open Seeker.Homes223 (full)

theorem lapStep (s : Room) :
    FieldLap130.afterLap true s = ((s.1.1,lap s.1.2),s.2) := rfl

theorem motion (s : Room) : Executes step flight s (move s) := by
  have ex : Executes step flight s (FieldLap130.afterLap true (FieldLap130.afterLap true s)) :=
    (executes_append step (FieldLap130.lap true) (FieldLap130.lap true) s _).mpr
      ⟨_,FieldLap130.run true s,FieldLap130.run true _⟩
  rw [lapStep,lapStep] at ex
  exact ex

theorem free : charge flight = ∅ := by
  rw [flight,charge_append,FieldLap130.cost,Finset.empty_union]

theorem checkCost (p : V3) (a : Bool) : charge (get p a) = {key p a} := by
  simp [get,mk,rd,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE,key,addr]

theorem kept (p : V3) (a : Bool) (s : Room) : (put p a s).1.1 (addr p a) = true := by
  change Function.update s.1.1 (addr p a) true (addr p a) = true
  exact Function.update_self ..

theorem run (p : V3) (a : Bool) (s : Room) (live : runs (mk p a) s) :
    Executes step (get p a) s (put p a s) :=
  ⟨_,⟨live,rfl⟩,_,⟨kept p a s,rfl⟩,rfl⟩

theorem read (p : V3) (a : Bool) (s : Room) :
    (∃ z, Executes step (get p a) s z) ↔ runs (mk p a) s := by
  constructor
  · rintro ⟨_,_,h,_⟩
    exact h.1
  · exact fun h => ⟨_,run p a s h⟩

theorem sameEntry (s : Room) (p : V3) (a : Bool) (h : s.1.1 (addr p a) = true) :
    (put p a s).1.1 = s.1.1 := by
  change Function.update s.1.1 (addr p a) true = _
  rw [← h,Function.update_eq_self]

theorem viaCost : charge via = {key bend true} := by
  simp [via,charge_append,free,checkCost]

end Seeker.Relative225

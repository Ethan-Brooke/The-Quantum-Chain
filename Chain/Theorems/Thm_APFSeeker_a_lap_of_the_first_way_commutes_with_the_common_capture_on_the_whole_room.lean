/-
APF Foundation Ledger — private research, Seeker 256
name: APFSeeker_a_lap_of_the_first_way_commutes_with_the_common_capture_on_the_whole_room
title: The first lap commutes with capture on the complete room
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Timing247, Contact249 and Arrival255.
statement: The first lap commutes with capture on the complete room. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoPositiveReadsInsideTheOriginalComparison

set_option autoImplicit false

namespace Seeker.Start256

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255

theorem sameCapture {x y : Room} (e : x.2 = y.2) : (captured x).2 = (captured y).2 :=
  (First224.separate onset (enter x).1 (enter y).1).1 e

theorem gridOnly {x y : Room} (e : x.1 = y.1) : (later x).1 = (later y).1 :=
  let k : x.1.1 = y.1.1 := congrArg Prod.fst e
  let j : x.1.2 = y.1.2 := congrArg Prod.snd e
  Prod.ext k ((First224.separate delay (FieldLap130.run true x) (FieldLap130.run true y)).2 j)

theorem interchange (x : Room) : later (captured x) = captured (later x) := by
  apply Prod.ext
  · exact (gridOnly (enter x).2.2.1).trans (enter (later x)).2.2.1.symm
  · have a : (later (captured x)).2 = (captured x).2 := rfl
    exact a.trans (sameCapture (x := x) (y := later x) rfl)

theorem clocks (x : Room) (i : Bool) :
    charge (pause i) = ∅ ∧ Executes step (pause i) x (atTime i x) ∧
    Executes step (pause i) (captured x) (captured (atTime i x)) := by
  cases i
  · refine ⟨FieldLap130.cost true,FieldLap130.run true x,?_⟩
    change Executes step delay (captured x) (captured (later x))
    exact (congrArg (Executes step delay (captured x)) (interchange x)).mp
      (FieldLap130.run true (captured x))
  · exact ⟨rfl,rfl,rfl⟩

theorem savedAtSource (m : Memory) : tag (src m) = savedBit m := by
  have a := (enter (src m)).2.2.2.2.2.1
  have b := (enter (entrance m true)).2.2.2.2.2.1
  have e := sameCapture (x := src m) (y := entrance m true) rfl
  exact a.symm.trans ((congrArg (fun v : Memory => LawsOfForm.value (v.1 0)) e).trans b)

end Seeker.Start256

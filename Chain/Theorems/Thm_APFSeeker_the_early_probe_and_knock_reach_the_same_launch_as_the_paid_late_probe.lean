/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_the_early_probe_and_knock_reach_the_same_launch_as_the_paid_late_probe
title: Sampling before the first knock and before reset gives the identical service input to the paid lower probe
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: Sampling before the first knock and before reset gives the identical service input to the paid lower probe. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_order_can_reverse_at_the_same_original_writer_and_three_addresses
import Theorems.Thm_APFSeeker_the_held_contact_and_the_field_can_be_read_together_before_the_first_knock

set_option autoImplicit false

namespace Seeker.Order264

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord)
open Seeker.Past245 (W)
open Seeker.Knock132 (nativeWord after)
open Seeker.Contact249 (choose upper)
open Seeker.Past245 (twiceHere)
open Seeker.Timing247 (onset captured)
open Seeker.Arrival255 (src delay later)
open Seeker.Start256 (pause atTime savedBit watch remaining splitAfter)
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Write259 (cleared focused)
open Seeker.Probe262 (gate ask spent)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.FieldLap130 (lap)
open Seeker.Match128 (six)

theorem retained (m : Memory) (i : Bool) :
    (heard m i).1 = (Probe262.selected m i).1 ∧
    (heard m i).2 = (captured (src m)).2 := by
  refine ⟨?_,Gate258.marks m i⟩
  exact congrArg (TiedGrid.act (.mk (0,0) true Origin248.bottom i)) (cut m i)

theorem rebuild (s : Room) (f : TiedGrid.St) :
    Executes step clear (after 0 (f,(captured s).2)) (f,Pair083.named83) := by
  let x : Room := (f,s.2)
  have e : captured x = (f,(captured s).2) :=
    Prod.ext (Timing247.enter x).2.2.1 (Start256.sameCapture (x := x) (y := s) rfl)
  rw [← e]
  exact resetFrom x

theorem atReset (m : Memory) (i : Bool) :
    Executes step clear (after 0 (heard m i)) (Probe262.selected m i) := by
  obtain ⟨g,k⟩ := retained m i
  have h : heard m i = ((Probe262.selected m i).1,(captured (src m)).2) := Prod.ext g k
  rw [h]
  exact rebuild (src m) _

theorem homeward (m : Memory) (i : Bool) :
    Executes step turnBack (Probe262.selected m i) (Probe262.start m i) :=
  (executes_append step _ _ _ _).mpr
    ⟨_,FieldLap130.run true _,FieldLap130.run false _⟩

theorem launch (m : Memory) (i : Bool) :
    Executes step (filtered i (savedBit m) i) (src m) (Probe262.start m i) := by
  have w := (together m i (savedBit m) i (heard m i)).mpr ⟨rfl,rfl,rfl⟩
  have k := Knock132.nativeRuns 0 (heard m i)
  have h : filtered i (savedBit m) i =
      (((listen i (savedBit m) i).append (nativeWord 0)).append clear).append turnBack := by
    simp only [filtered,decompose,clear,Word.append_assoc]
  rw [h,executes_append]
  refine ⟨_,?_,homeward m i⟩
  rw [executes_append]
  exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,w,k⟩,atReset m i⟩

theorem afterEither (m : Memory) (i : Bool) :
    Executes step (lateStart m i) (src m) (Probe262.start m false) := by
  have e : runs (gate false) (meet m) :=
    (gateOn (x := meet m) (y := arrive m false) rfl false).mpr
      ((gateOn (cut m false) false).mpr (Probe262.opens m false))
  have p : Executes step (sample false) (meet m) (after 0 (heard m false)) :=
    ⟨_,⟨e,rfl⟩,rfl⟩
  rw [lateStart,executes_append]
  refine ⟨_,?_,homeward m false⟩
  rw [executes_append]
  exact ⟨_,(splitAfter (merge m i).1 _ _).mpr p,atReset m false⟩

end Seeker.Order264

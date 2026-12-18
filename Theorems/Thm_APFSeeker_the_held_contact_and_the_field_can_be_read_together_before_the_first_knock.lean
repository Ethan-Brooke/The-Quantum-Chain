/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_the_held_contact_and_the_field_can_be_read_together_before_the_first_knock
title: Back to back native tests on the same unreset room determine the contact and arriving row separately
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: Back to back native tests on the same unreset room determine the contact and arriving row separately. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_OneKnockAcrossOneFlightAtTheOriginalReceiver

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

theorem beforeRead (m : Memory) (i : Bool) :
    Executes step (onset.append (pause i)) (src m) (arrive m i) :=
  (executes_append step _ _ _ _).mpr
    ⟨_,(Timing247.enter (src m)).1,(Start256.clocks (captured (src m)) i).2.1⟩

theorem contactHere (m : Memory) (i b : Bool) (z : Room) :
    Executes step (watch b) (arrive m i) z ↔ savedBit m = b ∧ z = arrive m i := by
  have e := Start256.onlyRead m b
  rw [Start256.watchRoom,and_iff_left rfl] at e
  rw [Start256.watchRoom,Gate258.marks m i,e]

theorem gateOn {x y : Room} (e : x.1 = y.1) (j : Bool) :
    runs (gate j) x ↔ runs (gate j) y := by
  simp only [gate,runs,e]

theorem cut (m : Memory) (i : Bool) : (arrive m i).1 = (cleared m i).1 :=
  Gate258.grid m i

theorem sampleAt (m : Memory) (i j : Bool) (z : Room) :
    Executes step (sample j) (arrive m i) z ↔ i = j ∧ z = heard m i := by
  have g := (gateOn (cut m i) j).trans (Probe262.sideIff m i j)
  constructor
  · rintro ⟨p,⟨r,rfl⟩,t⟩
    have a := (g.mp r).symm
    subst j
    exact ⟨rfl,Eq.symm t⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,⟨g.mpr rfl,rfl⟩,rfl⟩

theorem together (m : Memory) (i b j : Bool) (z : Room) :
    Executes step (listen i b j) (src m) z ↔
      savedBit m = b ∧ i = j ∧ z = heard m i := by
  rw [listen,Word.append_assoc,splitAfter (beforeRead m i),executes_append]
  constructor
  · rintro ⟨x,p,q⟩
    obtain ⟨e,rfl⟩ := (contactHere m i b x).mp p
    exact ⟨e,(sampleAt m i j z).mp q⟩
  · rintro ⟨e,h,d⟩
    exact ⟨_,(contactHere m i b _).mpr ⟨e,rfl⟩,(sampleAt m i j _).mpr ⟨h,d⟩⟩

theorem comparison (m : Memory) (i : Bool) :
    (∃ b z, Executes step (listen i b b) (src m) z) ↔ agrees (arrive m i) := by
  rw [Gate258.matchIff]
  constructor
  · rintro ⟨b,z,h⟩
    obtain ⟨e,t,_⟩ := (together m i b b z).mp h
    exact e.trans t.symm
  · intro h
    exact ⟨i,_,(together m i i i _).mpr ⟨h,rfl,rfl⟩⟩

end Seeker.Order264

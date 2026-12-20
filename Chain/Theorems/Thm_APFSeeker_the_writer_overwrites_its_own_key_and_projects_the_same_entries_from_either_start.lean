/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_the_writer_overwrites_its_own_key_and_projects_the_same_entries_from_either_start
title: A prior home projection leaves precisely the same room after the original pair writer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: A prior home projection leaves precisely the same room after the original pair writer. Supplied original world and source. Both schedules use the original pair address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheHomeColumnsAndTheFourDestinationReadings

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

open Seeker.Source241 (initial alive)
open APFPaper6.TwoWaysGrid (gainPair)

theorem serviceAtSlice (x : Room) (j : Joint2) (use : Bool)
    (loc : x.1.2 site = onlyAtJ site site (sectionAt j use) site)
    (live : alive j) :
    runs (TurnWriter.writer site) (six x) ∧
    (written x).1.2 = (written (initial j)).1.2 := by
  let a := sectionAt j use
  let t : Room := ((x.1.1,onlyAtJ site site a),x.2)
  have hit : alive a := by cases use <;> exact live
  have g := (Source241.opens t a rfl).mpr (fun h => hit (Prod.ext h.1 h.2.1))
  have s := Arrival255.onSix (s := x) (t := t) ⟨rfl,loc,rfl⟩
  have e := Arrival255.writeHere s (z := written t) ⟨g,rfl⟩
  refine ⟨e.1,?_⟩
  have w : written x = written t := e.2.symm
  rw [w,Source241.fieldAtWrite t a rfl,Source241.fieldAtWrite (initial j) j rfl]
  cases use <;> rfl

theorem sameRoom (x : Room) (j : Joint2) (use : Bool)
    (loc : x.1.2 site = onlyAtJ site site (sectionAt j use) site)
    (book : ∀ r, r ≠ Write259.key → x.1.1 r = false)
    (marks : x.2 = named83) (live : alive j) :
    runs (TurnWriter.writer site) (six x) ∧ written x = written (initial j) := by
  obtain ⟨h,f⟩ := serviceAtSlice x j use loc live
  refine ⟨h,Prod.ext (Prod.ext ?_ f) marks⟩
  funext r
  change Function.update x.1.1 Write259.key true r =
    Function.update (fun _ => false) Write259.key true r
  by_cases e : r = Write259.key
  · rw [e,Function.update_self,Function.update_self]
  · rw [Function.update_of_ne e,Function.update_of_ne e,book r e]

end Seeker.Home263

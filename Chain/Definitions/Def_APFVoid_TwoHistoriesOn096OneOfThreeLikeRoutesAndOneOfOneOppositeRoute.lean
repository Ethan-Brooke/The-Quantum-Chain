/-
name: APFVoid_TwoHistoriesOn096OneOfThreeLikeRoutesAndOneOfOneOppositeRoute
title: Two histories on 096, one of three like routes and one of one opposite route
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, three against one, Closet void/three-against-one-096, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 high, low, signal, reference, detector, port: the places. make, addr: a mark at a place, and its address. nil4, pulse, lap: rows of the grid. Trial, Flight, Mark, Reached: a history with its whole word. first, backHome,
 toLow, common, branch, arrived, isolated: the two histories. readWord, sharedKeys, compareWord, seed, arrivals: the question, the keys and what arrives.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheLapsAfterTheServiceOf096TheirFieldsTheTerminalWordAndTheTwoSelections
import Theorems.Thm_APFVoid_one_launch_of_096_gives_every_net_count_by_waiting_two_selections_split_it_on_both_sides_and_one_shared_step_makes_two_histories_one

set_option autoImplicit false

noncomputable section

namespace Astra.ThreeAgainstOne096

open APFPaper6 APFPaper6.TurnRule3 APFPaper1.Continuation APFOne

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (lapRuns91 move91 flightWord91)

open Astra.EmissionMultiplicity

def high : V3 := ⟨1,1,1⟩

def low : V3 := ⟨1,-1,1⟩

def signal : V3 := ⟨4,2,4⟩

def reference : V3 := ⟨4,0,2⟩

def detector : V3 := ⟨3,1,3⟩

def port (single : Bool) := if single then low else high

def make (q : V3) (b : Bool) : Fr gTwo gTwo := .grid _ (.mk (0,0) false q b)

def addr (q : V3) (b : Bool) : Rec gTwo := inlE gTwo (TiedGrid.wayRec false (0,0) q b)

def nil4 : Num4 := ⟨0,0,0,0⟩

def pulse (q : V3) (v : Num4) : Row := fun p => if p=q then v else nil4

def lap (f : Row) : Row := MarkGrid.tickField 0 (MarkGrid.tickField 2 (MarkGrid.tickField 1 f))

-- A prefix always carries its complete word from the same original source.

structure Trial where
  word : W
  room : Room

def Flight (t : Trial) : Trial := ⟨t.word.append flightWord91,move91 t.room⟩

def Mark (t : Trial) (q : V3) (b : Bool) : Trial :=
  ⟨t.word.append (.single (make q b)),act (make q b) t.room⟩

def Reached (t : Trial) := Executes step t.word source t.room

def first : Trial := ⟨armRun false 0,armState false 0⟩

def backHome := Mark (Flight first) site false

def toLow := Mark (Flight backHome) low true

def common := Flight (Mark (Flight toLow) site false)

def branch (single : Bool) := Mark common (port single) true

def arrived (single : Bool) := Flight (Flight (Flight (branch single)))

def readWord (q : V3) (b : Bool) : W := .cons selectRow (.single (make q b))

def seed (single : Bool) : Num4 := if single then ⟨0,4,0,0⟩ else ⟨-4,0,0,0⟩

def arrivals (single : Bool) := lap (lap (lap (pulse (port single) (seed single))))

def sharedKeys := insert (addr high true) (insert (addr low true) (insert (addr site false) keys))

def compareWord (single : Bool) := (Flight (arrived single)).word.append (readWord detector false)

def isolated (single : Bool) : Trial := ⟨(arrived single).word.append (terminalWord signal),
  selectedRoom signal (arrived single).room⟩

end Astra.ThreeAgainstOne096

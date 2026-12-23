/-
name: APFVoid_TheThreeRoutesOf096TheirFilterAndTheWordsOfTheTwoPreparations
title: The three routes of 096, their filter, and the words of the two preparations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/multiplicity_096 and opposite_deletion, 22 December 2026, on his yes of 09:46 to MSG builder 615; research,
 carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 1. startSite, meeting, otherMid, remote, selectBack: the places and the selection.
 2. packet, middle, full, reduced and their words: the two preparations.
 3. Triple, placeLap, halfway, finish, survivor, plusRoute, minusRoute, routeWeight: the routes and their weights.
 4. atFirst, atSecond, isolated, isolatedWord: each route alone.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheLapsAfterTheServiceOf096TheirFieldsTheTerminalWordAndTheTwoSelections
import Theorems.Thm_APFVoid_one_launch_of_096_gives_every_net_count_by_waiting_two_selections_split_it_on_both_sides_and_one_shared_step_makes_two_histories_one

set_option autoImplicit false

namespace Astra.OppositeDeletion096
noncomputable section

open APFPaper6 APFPaper6.TurnRule3 APFPaper1.Continuation APFOne

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (lapRuns91 move91 flightWord91)

open Astra.EmissionMultiplicity

def startSite : V3 := ⟨-1,-1,-1⟩

def meeting : V3 := ⟨2,0,2⟩

def otherMid : V3 := ⟨1,-1,1⟩

def remote : V3 := ⟨0,-2,0⟩

def selectBack : Fr gTwo gTwo := .grid _ (.mk (0,0) false startSite false)

def packet : Room := act selectBack flying

def middle : Room := move91 (move91 packet)

def full : Room := move91 middle

def reduced : Room := move91 (act (probe returnSite) middle)

def middleWord : W := ((flyingWord.append (.single selectBack)).append flightWord91).append flightWord91

def fullWord : W := middleWord.append flightWord91

def reducedWord : W := (middleWord.append (.single (probe returnSite))).append flightWord91

def nil4 : Num4 := ⟨0,0,0,0⟩

def lap (f : Row) : Row := MarkGrid.tickField 0 (MarkGrid.tickField 2 (MarkGrid.tickField 1 f))

def mask (q : V3) (b : Bool) (f : Row) : Row := fun p =>
  if p=q then MarkWorld.partOn b (f p) else nil4

def pulse (q : V3) (v : Num4) : Row := fun p => if p=q then v else nil4

def midRow := lap (lap (pulse startSite ⟨0,0,0,-4⟩))

def address (w : Bool) (q : V3) (b : Bool) : Rec gTwo :=
  inlE gTwo (TiedGrid.wayRec w (0,0) q b)

def midKey := address false returnSite true

def backKey := address false startSite false

def baseKeys := insert midKey (insert backKey keys)

/-- Three successive headings along one axis. Each lap uses y, z, then x. -/
abbrev Triple := Bool × Bool × Bool

def advance (k : Fin 3) (b : Bool) (p : V3) := if b then MarkGrid.ahead k p else MarkGrid.behind k p

def placeLap (x y z : Bool) (p : V3) := advance 0 x (advance 2 z (advance 1 y p))

def halfway (x y z : Triple) :=
  placeLap x.2.1 y.2.1 z.2.1 (placeLap x.1 y.1 z.1 startSite)

def finish (x y z : Triple) := placeLap x.2.2 y.2.2 z.2.2 (halfway x y z)

def straight : Triple := (true,true,true)

def survivor : Triple := (true,true,false)

def plusRoute : Triple := (true,false,true)

def minusRoute : Triple := (false,true,true)

def partStep (s : Bool) (v : Num4) := MarkWorld.partOn s (MarkWorld.relay v)

def weightLap (s : Bool) (v : Num4) := partStep true (partStep true (partStep s v))

def routeWeight (s : Triple) := weightLap s.2.2 (weightLap s.2.1 (weightLap s.1 ⟨0,0,0,-4⟩))

def firstStop (dir : Bool) : V3 := if dir then site else ⟨0,-2,0⟩

def secondStop (p : Triple) := halfway straight p straight

def atFirst (p : Triple) := act (probe (firstStop p.1)) (move91 packet)

def atSecond (p : Triple) := act (probe (secondStop p)) (move91 (atFirst p))

def isolated (p : Triple) := move91 (atSecond p)

def baseWord : W := flyingWord.append (.single selectBack)

def isolatedWord (p : Triple) : W :=
  let first := (baseWord.append flightWord91).append (.single (probe (firstStop p.1)))
  let second := (first.append flightWord91).append (.single (probe (secondStop p)))
  second.append flightWord91

end

end Astra.OppositeDeletion096

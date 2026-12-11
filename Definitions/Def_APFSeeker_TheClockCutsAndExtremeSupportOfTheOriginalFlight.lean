/-
APF Foundation Ledger — reconstruction for Sib 325 item 3.
name: APFSeeker_TheClockCutsAndExtremeSupportOfTheOriginalFlight
title: The three physical clock cuts, exact support and native probe of the original outward flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 101 original flight and tick cuts, 102 sharp profile depth, 105 launch commutator.
status: The supplied original serving world and its actual outward flights.
statement: These words keep the two-place world and use only its existing original fragments.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheArmedOneAndTwoFlightWordsOfTheOriginalGrid
import Definitions.Def_APFSeeker_SharedWordsFromServiceLocal92

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWays (Joint2 secondOpen)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond onlyAtJ openSecondAt gainPair)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay SideOpen)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFMark.Inside (twoModulators)
open Seeker.Lineage091 (flightWord91 move91)
open Seeker.Lineage092 (served92)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Service097 (LocalWord)

namespace Seeker.Coupling
/-- Sum of the three coordinates of the second site of a field entry. -/
def height (p : V3) := p.x + p.y + p.z
end Seeker.Coupling

namespace Seeker.Orbit101
/-- An arbitrary finite number of complete three-tick flights on the original grid. -/
def laps101 : ℕ → LocalWord
  | 0 => .nil _
  | n+1 => (laps101 n).append flightWord91

end Seeker.Orbit101

namespace Seeker.Bill101
open Seeker.Orbit101 (laps101)
/-- The original whole service and its repeated outward flights. -/
def outward101 (n : ℕ) : LocalWord := Seeker.Coupling.trial.append (laps101 n)
end Seeker.Bill101

namespace Seeker.TickOrbit101
/-- The three original cuts of a complete flight. -/
inductive Offset where | first | second | third

def phase : Offset → GCtx
  | .first => (0,0)
  | .second => (0,1)
  | .third => (0,2)

abbrev clock (o : Offset) : Ctx := (phase o,twoModulators)
def next : Offset → Offset | .first => .second | .second => .third | .third => .first

def tick : (o : Offset) → Fr (clock o) (clock (next o))
  | .first => .grid _ (.tick2 (0,0))
  | .second => .grid _ (.tick2 (0,1))
  | .third => .grid _ (.tick2 (0,2))

def pre : (o : Offset) → Word Fr gTwo (clock o)
  | .first => .nil _
  | .second => .single (tick .first)
  | .third => .cons (tick .first) (.single (tick .second))

def tail : (o : Offset) → Word Fr (clock (next o)) gTwo
  | .first => .cons (tick .second) (.single (tick .third))
  | .second => .single (tick .third)
  | .third => .nil _

def placed : (o : Offset) → Room → St (clock o)
  | .first, r => r
  | .second, r => act (tick .first) r
  | .third, r => act (tick .second) (act (tick .first) r)

end Seeker.TickOrbit101

open Seeker.Coupling (height)
open Seeker.Orbit101 (room101)
open Seeker.TickOrbit101 (Offset placed clock)

namespace Seeker.Radius102
/-- The part of one joint that reaches the next positive extreme. -/
def front (j : Joint2) : Joint2 :=
  (⟨(relay j.1).r,(relay j.1).x,0,0⟩,⟨(relay j.2).r,(relay j.2).x,0,0⟩)

def bounded (F : JField) (h : ℤ) : Prop := ∀ p q, h < height q → F p q = zeroJ
def sharp (F : JField) (h : ℤ) : Prop :=
  bounded F h ∧ ∃ q, height q = h ∧ front (F site q) ≠ zeroJ
def visible (F : JField) (h : ℤ) : Prop := ∃ q, height q = h ∧ openSecondAt q true F

def phaseTicks : Offset → ℕ | .first => 0 | .second => 1 | .third => 2
def elapsed (n : ℕ) (o : Offset) : ℤ := 3*(n : ℤ)+(phaseTicks o : ℕ)
abbrev reached (n : ℕ) (o : Offset) (y : Room) := placed o (room101 n y)

def test (o : Offset) (q : V3) : Word Fr (clock o) (clock o) :=
  .single (.grid _ (.mk (Seeker.TickOrbit101.phase o) false q true))

def outward (n : ℕ) (o : Offset) := (Seeker.Bill101.outward101 n).append (Seeker.TickOrbit101.pre o)
def checked (n : ℕ) (o : Offset) (q : V3) := (outward n o).append (test o q)
def probeKey (o : Offset) (q : V3) : Rec gTwo := .inl (TiedGrid.wayRec false (Seeker.TickOrbit101.phase o) q true)

end Seeker.Radius102

namespace Seeker.Commute105
/-- The original aligned continuation reading. -/
abbrev Reading := WordFrom Fr gTwo → Prop

end Seeker.Commute105

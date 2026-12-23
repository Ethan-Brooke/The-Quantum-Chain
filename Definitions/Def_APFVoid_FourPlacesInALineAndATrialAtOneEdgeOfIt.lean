/-
name: APFVoid_FourPlacesInALineAndATrialAtOneEdgeOfIt
title: Four places in a line and a trial at one edge of it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Seat, Card, Line, four, Edge, left, mate, swap, enabled, stop, pair, obs, arm, Try, permits, waitFor, Pass, load. With the wait that goes with each answer.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoListsInOneLineAndThePairsStillToMeet
import Theorems.Thm_APFVoid_For_any_two_finite_lists_set_side_by_side_a_rule_that_lets_only_neighbours_meet_and_change_places_always_ends_and_by_then_each_of_the_one_has_met_each_of_the_other_once

set_option autoImplicit false

namespace Astra.Line096

open Crossings096 Crossings096.Tile

open TwoInputs096 (Phase lamp)

open JointFlight096 (Slot laps)

open JointReading096 (encounter)

abbrev Seat := Option Phase

abbrev Card := Tile Seat

structure Line where
  a : Card
  b : Card
  c : Card
  d : Card

def four (t : Line) := [t.a,t.b,t.c,t.d]

inductive Edge | ab | bc | cd

open Edge

def left (t : Line) : Edge → Card | ab => t.a | bc => t.b | cd => t.c

def mate (t : Line) : Edge → Card | ab => t.b | bc => t.c | cd => t.d

def swap (t : Line) : Edge → Line
  | ab => ⟨t.b,t.a,t.c,t.d⟩
  | bc => ⟨t.a,t.c,t.b,t.d⟩
  | cd => ⟨t.a,t.b,t.d,t.c⟩

def enabled (t : Line) (i : Edge) := face (left t i) && !(face (mate t i))

def stop (t : Line) := !(enabled t ab || enabled t bc || enabled t cd)

def pair (t : Line) (i : Edge) := (payload (left t i),payload (mate t i))

def obs (x : Seat × Seat) := encounter x.1 x.2

def arm (s : Slot) := s.map lamp

abbrev Try := Edge × Option Bool

def permits (t : Line) (u : Try) :=
  enabled t u.1 && (arm (obs (pair t u.1)) == u.2)

def waitFor : Option Bool → ℕ
  | none => 4
  | some true => 6
  | some false => 2

inductive Pass : Line → List Try → List (Seat × Seat) → Prop
  | finish (t) : stop t=true → Pass t [] []
  | next (t) (i) {p l} : enabled t i=true → Pass (swap t i) p l →
      Pass t ((i,arm (obs (pair t i)))::p) (pair t i::l)

def load (x y z w : Seat) : Line := ⟨L x,L y,R z,R w⟩

end Astra.Line096

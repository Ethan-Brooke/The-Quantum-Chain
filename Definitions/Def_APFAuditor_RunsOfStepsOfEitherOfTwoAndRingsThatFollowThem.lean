/-
name: APFAuditor_RunsOfStepsOfEitherOfTwoAndRingsThatFollowThem
title: Runs of steps of either of two and rings that follow them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 300 (Closet auditor/300), 23 December 2026, 13:21, her answer to Sib 670; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Hist, Pair, step, travel, pos, route, go, back, bit, Direct, Stable, chart, total. A ring is direct if it rests or goes one quarter on at each step and its input goes by the pair. The total is a fixed signed sum.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheRingOfEightMarksGivenAFormOfHowTwoStand
import Theorems.Thm_APFSib_the_ring_of_eight_marks_goes_one_way_round_when_what_it_is_given_is_crossed_so_given_a_form_of_how_two_stand_it_is_such_a_ring_and_three_crossings_are_one_step_back

set_option autoImplicit false

namespace APFAuditor.Paths300

open APFSib.PutTogether APFSib.ThisIsAdditivity APFSib.Proposition

abbrev Hist := List Bool

abbrev Pair := Stand × Stand

def step (b : Bool) (v : Pair) : Pair :=
  if b then (knock v.1,v.2) else (v.1,knock v.2)

def travel : Hist → Pair → Pair
  | [], v => v
  | b :: p, v => step b (travel p v)

def pos (p : Hist) : Pair := travel p (rest,rest)

def route (b : Bool) : Stand → Hist
  | (false,false) => []
  | (true,false) => [b]
  | (true,true) => [b,b]
  | (false,true) => [b,b,b]

def go (v : Pair) : Hist := route true v.1 ++ route false v.2

def back (v : Pair) : Hist := go ((v.1.2,v.1.1),(v.2.2,v.2.1))

/-- Complement of the actual settled input, sufficient to test for a crossing. -/
def bit (x : Stand) := x.1 ^^ x.2

structure Direct (z : Hist → Stand) : Prop where
  once : ∀ b p, z (b :: p) = z p ∨ z (b :: p) = knock (z p)
  drive : ∀ p q, pos p = pos q → bit (z p) = bit (z q)

def Stable (z : Hist → Stand) := ∀ p, pos p = (rest,rest) → z p = z []

variable {z : Hist → Stand}

def chart (z : Hist → Stand) (x y : Stand) := z (go (x,y))

variable {n : ℕ} (w : Fin n → GaussianInt) (r : Fin n → Hist → Stand)

def total (S : Finset (Fin n)) (p : Hist) := ∑ i ∈ S, w i * num (r i p)

end APFAuditor.Paths300

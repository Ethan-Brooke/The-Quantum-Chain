/-
name: APFVoid_TwoListsInOneLineAndThePairsStillToMeet
title: Two lists in one line and the pairs still to meet
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Tile, face, payload, right, due, openEdge, Run. The count of pairs is used in the proof and not in the run.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheWordsOfferedForAListOfPairs
import Theorems.Thm_APFVoid_With_both_flights_offered_at_each_place_just_one_whole_word_runs_and_a_balanced_partner_hides_every_family_of_the_other_side_in_the_finished_room

set_option autoImplicit false

namespace Astra.Crossings096

variable {A : Type}

inductive Tile (A : Type) where
  | L : A → Tile A
  | R : A → Tile A

open Tile

def face : Tile A → Bool | L _ => true | R _ => false

def payload : Tile A → A | L a | R a => a

/-- A proof inventory only. The motion rule reads just two neighbours. -/
def right : List (Tile A) → List A
  | [] => []
  | L _::xs => right xs
  | R b::xs => b::right xs

def due : List (Tile A) → List (A × A)
  | [] => []
  | R _::xs => due xs
  | L a::xs => (right xs).map (Prod.mk a) ++ due xs

def openEdge (l : List (Tile A)) : Prop :=
  ∃ p q a b, l=p ++ L a::R b::q

/-- Every finite legal prefix can be finished. Every finished run has
    exactly the same multiset, including repeated values. -/
inductive Run : List (Tile A) → List (A × A) → Prop
  | endHere {t} : ¬openEdge t → Run t []
  | next (p q : List (Tile A)) (a b : A) {xs} : Run (p ++ R b::L a::q) xs →
      Run (p ++ L a::R b::q) ((a,b)::xs)

end Astra.Crossings096

/-
name: APFSeeker_ListsOfGatesToRefreshAndTheTwoWaysOutOfTheBlankRing
title: Lists of gates to refresh and the two ways out of the blank ring
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 362 (Closet seeker/362), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Selection, pick, allEight, refresh, finish, effective, enter, delay, exitMasks, target. The lists do not depend on the start.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheStateWithAllGatesBlankAndHistoriesThatShutItOut
import Theorems.Thm_APFSEO_A_crossing_is_safe_exactly_when_it_wakes_the_ring_and_leaves_no_way_to_the_state_with_all_eight_gates_blank_so_shutting_out_that_one_state_gives_the_count_of_knocks

set_option autoImplicit false

namespace Blank362

open LawsOfForm CausalOrder OwnMotion

open APFPaper5.K1.SideAndRing (St held knock)

open APFSib.E4AsWritten (TurnsSome)

abbrev Selection := Fin 8 → Bool

def pick (l : List (Fin 8)) : Selection := fun i => decide (i ∈ l)

def allEight : Selection := fun _ => true

/-- Recompute selected gates from the OLD gates. No new assignment of gate values. -/
def refresh (d : Bool) (u : Gates) (q : Selection) : Gates :=
  fun i => if q i then eightStep d u i else u i

def finish (d : Bool) (u : Gates) (l : List Selection) := l.foldl (refresh d) u

def effective (d : Bool) (u : Gates) : List Selection → Bool
  | [] => true
  | q :: l => decide (refresh d u q ≠ u) && effective d (refresh d u q) l

/-- The same four masks after feedback, one refresh and feedback again. -/
def enter : List Selection :=
  [pick [0,1,2,3,4,5], pick [1,2,3,5,6,7], pick [0,4,6,7], allEight]

def delay : ℕ → List Selection
  | 0 => []
  | n+1 => allEight :: allEight :: delay n

/-- Either exit is a fixed list, independent of the starting phase and input. -/
def exitMasks (b : Bool) : List Selection :=
  if b then
    [pick [0,1,3,4,5,6,7], pick [0,1,3,4,5,6,7], pick [2,4,7]]
  else
    [pick [0,1,2,4,5,6,7], pick [0,1,2,4,5,6,7], pick [0,3,6]]

def target (d b : Bool) : St :=
  if d then (if b then z2 else z0) else (if b then z3 else z1)

end Blank362

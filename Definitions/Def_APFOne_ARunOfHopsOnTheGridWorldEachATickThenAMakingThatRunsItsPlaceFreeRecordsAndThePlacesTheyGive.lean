/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 721; research, record 196)
name: APFOne_ARunOfHopsOnTheGridWorldEachATickThenAMakingThatRunsItsPlaceFreeRecordsAndThePlacesTheyGive
title: A run of hops on the grid world, each a tick then a making that runs; its place-free records, and the
 places they give
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 10:24 Pacific: "yes", to step 3's check of this seat's plan for
 deriving the grid: on the grid world, do the makings' records with the place left out carry the position the run
 reached? The world is the one-way grid world of Def_APFPaper6_MarksOnTheGrid: a record is (place, axis, side); a
 tick from context k is along axis k + 1; a making runs only where its side is open.
status: SUPPLIED definitions; nothing here is an input or a claim.
statement: in words.
 1. step k s p: one place along axis k, ahead on the first side, behind on the second.
 2. coord k p: a place's whole-number coordinate along axis k.
 3. placesFrom c o ss, lastPlace c o ss: from place o and context c, the places reached by stepping on each side
    of ss in turn, the axis moving on by one each step as the contexts do; and the last of them.
 4. recordsOf c ss: the place-free records of such a run: each making's axis and side, with no place.
 5. HopRun c x L y: from state x in context c, a run of hops ends in state y; each hop is a tick, then a making at
    the place and on the side listed in L, and the making runs.
note: Research row: not an installed count change (record 196). No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFPaper6_MarksOnTheGrid
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace APFOne.PlaceFreeRecords

open APFPaper6.TurnRule3 APFPaper6.MarkGrid

/-- 1. One place along an axis: ahead on the first side, behind on the second. -/
def step (k : Fin 3) (s : Bool) (p : V3) : V3 := if s then ahead k p else behind k p

/-- 2. A place's coordinate along an axis. -/
def coord (k : Fin 3) (p : V3) : ℤ := ![p.x, p.y, p.z] k

/-- 3. The places a run of sides reaches from `o` in context `c`. -/
def placesFrom : Fin 3 → V3 → List Bool → List V3
  | _, _, [] => []
  | c, o, s :: ss => step (c + 1) s o :: placesFrom (c + 1) (step (c + 1) s o) ss

/-- 3. The last place such a run reaches. -/
def lastPlace : Fin 3 → V3 → List Bool → V3
  | _, o, [] => o
  | c, o, s :: ss => lastPlace (c + 1) (step (c + 1) s o) ss

/-- 4. The place-free records of such a run: each making's axis and side. -/
def recordsOf : Fin 3 → List Bool → List (Fin 3 × Bool)
  | _, [] => []
  | c, s :: ss => (c + 1, s) :: recordsOf (c + 1) ss

/-- 5. A run of hops, each a tick and then a making that runs. -/
inductive HopRun : Fin 3 → St → List (V3 × Bool) → St → Prop
  | nil (c : Fin 3) (x : St) : HopRun c x [] x
  | cons (c : Fin 3) (x : St) (a : V3) (s : Bool) (L : List (V3 × Bool)) (y : St) :
      runs (Fr.mk a (c + 1) s) (act (Fr.tick c) x) →
      HopRun (c + 1) (act (Fr.mk a (c + 1) s) (act (Fr.tick c) x)) L y → HopRun c x ((a, s) :: L) y

end APFOne.PlaceFreeRecords

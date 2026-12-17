/-
APF Foundation Ledger — private research, Seeker 230
name: APFSeeker_TwoFamiliesOfHeldRingsPerSliceAndATickUsingOnlyKnocksAndLists
title: A grid of held ring lists with one shared link table and no stored numerical field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 and 564, APFOccupant.AnyRings, APFSib.Links and Seeker 228.
statement: A grid of held ring lists with one shared link table and no stored numerical field. The links and product preparations are supplied.
note: No lane. No claim that the ring families are installed, that the stored marks supply them or that a counted premise is discharged.
-/
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two
import Definitions.Def_APFOne_TheQuarterTurnOneWorldAWaysNumberTurnedPlaceByPlaceAndTicksThatReadQuarterTurnLinks

set_option autoImplicit false

namespace Seeker.Held230

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.Quarter

/-- A list per heading. Each member is a held eight-mark ring. -/
abbrev Beads := List {s : APFPaper5.K1.SideAndRing.St // held s}

def family (l : Beads) : FamilyN 1 := l.map (fun s _ => s.val)
def number (l : Beads) : GaussianInt := numN (tallyN (family l)) 0

def turn (l : Beads) : Beads := l.map fun s =>
  ⟨knock s.val,
    (APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter
      s.val s.property).1⟩

abbrev Cell := Beads × Beads
def view (x : Cell) : Num4 :=
  ⟨(number x.1).re, (number x.1).im, (number x.2).re, (number x.2).im⟩
def spin (x : Cell) : Cell := (turn x.1, turn x.2)
def mix (x : Cell) : Cell :=
  (x.1 ++ turn x.2, x.1 ++ turn (turn (turn x.2)))
def carry (a : ZMod 4) (x : Cell) : Cell := spin^[a.val] x
def takeAt (k : Fin 3) (L : V3 → ZMod 4) (f : V3 → Cell) (p : V3) : Cell :=
  let b := MarkGrid.behind k p
  ((carry (L b) (mix (f b))).1, (carry (-(L p)) (mix (f (MarkGrid.ahead k p)))).2)

abbrev Square := Cell × Cell
abbrev Store := V3 → V3 → Square
def readPair (x : Square) : Joint2 := (view x.1, view x.2)
def field (f : Store) : JField := fun p q => readPair (f p q)
def transpose (x : Square) : Square :=
  ((x.1.1,x.2.1),(x.1.2,x.2.2))
def advance (L : LinksQ) (first : Bool) (k : Fin 3) (f : Store) : Store :=
  if first then fun p q => transpose
    (takeAt k (L k) (fun r => (transpose (f r q)).1) p,
     takeAt k (L k) (fun r => (transpose (f r q)).2) p)
  else fun p q =>
    (takeAt k (L k) (fun r => (f p r).1) q, takeAt k (L k) (fun r => (f p r).2) q)

def run (L : LinksQ) (w : List (Bool × Fin 3)) (f : Store) : Store :=
  w.foldl (fun s j => advance L j.1 j.2 s) f
def gridRun (L : LinksQ) (w : List (Bool × Fin 3)) (g : JField) : JField :=
  w.foldl (fun s j => if j.1 then tickFirstThrough j.2 (L j.2) s
    else tickSecondThrough j.2 (L j.2) s) g

def lastFive : List (Bool × Fin 3) :=
  [(false,2),(false,0),(false,1),(false,2),(false,0)]
def twoNumbers (x : Cell) : Fin 2 → GaussianInt := ![number x.1, number x.2]

end Seeker.Held230

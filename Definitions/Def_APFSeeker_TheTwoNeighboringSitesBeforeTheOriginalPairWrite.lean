/-
APF Foundation Ledger — private research, Seeker 199
name: APFSeeker_TheTwoNeighboringSitesBeforeTheOriginalPairWrite
title: The two neighboring cuts in the original six ticks and the two members delivered to a place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 500, Part 10, Seeker 091, 138 and 198, the original B06 launch and cyclic tick.
statement: The two neighboring cuts in the original six ticks and the two members delivered to a place. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_trial_distinguishes_the_price_the_profile_and_the_optional_openings

set_option autoImplicit false

namespace Seeker.Neighbors199

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField tickSecond zeroJ)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFSib.Undoing (Raw famSum splitA splitB)
open APFSib.Links (trueFrom)

abbrev early := TickOrbit101.clock .second
abbrev late := TickOrbit101.clock .third

def light : V3 := ⟨1,0,0⟩
def dark : V3 := ⟨0,2,0⟩

def throughFour : Word Fr gTwo early :=
  Coupling.three.append (.single (TickOrbit101.tick .first))

def throughFive : Word Fr gTwo late :=
  throughFour.append (.single (TickOrbit101.tick .second))

noncomputable def four (b : Bool) : St early :=
  act (TickOrbit101.tick .first) (Lineage091.move91 (launch b))

noncomputable def five (b : Bool) : St late :=
  act (TickOrbit101.tick .second) (four b)

noncomputable def six (b : Bool) : Room :=
  act (TickOrbit101.tick .third) (five b)

def takeRow (u v : Num4) (f : Num4 → Num4) := trueFrom (f u) (f v)

def arrival (F : JField) (k : Fin 3) (p : V3) (f : Num4 → Num4) : Joint2 :=
  let u := F site (behind k p)
  let v := F site (ahead k p)
  (takeRow u.1 v.1 f,takeRow u.2 v.2 f)

def rawRows (j : Joint2) := Raw j.1 ∧ Raw j.2

def gather (F : JField) (k : Fin 3) (p : V3) (out : Joint2) : Prop :=
  let a := arrival F k p splitA
  let b := arrival F k p splitB
  rawRows (F site (behind k p)) ∧ rawRows (F site (ahead k p)) ∧
    rawRows a ∧ rawRows b ∧ out.1 = famSum [a.1,b.1] ∧ out.2 = famSum [a.2,b.2]

noncomputable def fromLight (b : Bool) (f : Num4 → Num4) := arrival (four b).1.2 2 light f
noncomputable def fromDark (b : Bool) (f : Num4 → Num4) := arrival (five b).1.2 0 dark f

def belongs (b : Bool) (j : Joint2) : Prop :=
  j = fromDark b splitA ∨ j = fromDark b splitB

def equalRows (j : Joint2) := j.1 = j.2

end Seeker.Neighbors199

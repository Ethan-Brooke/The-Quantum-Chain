/-
APF Foundation Ledger — private research, Seeker 270
name: APFSeeker_TheExtremalPairAndTheFiveWorldTurns
title: The five placed turns and the two first-way flight lengths on the original field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, original APFOne, Raw267, Balance268, Seeker 269 and Sib 594.
statement: The five placed turns and the two first-way flight lengths on the original field. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSib_TheWholeWorldTurnedThreeHalfTurnsAndAThirdTurnOfTwoCopiesInSpace
import Theorems.Thm_APFSeeker_the_old_address_can_screen_the_wait_but_is_not_required_to_do_so

set_option autoImplicit false

namespace Seeker.Persistence270

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

open APFSib.WorldTurned
open Seeker.FieldLap130 (singleLap)

def corner (i : Bool) : V3 :=
  let n : ℤ := if i then 3 else 4
  ⟨n,-n,-n⟩

def place (p : V3) : Pos3 := (p.x,p.y,p.z)
def atPlace (p : Pos3) : V3 := ⟨p.1,p.2.1,p.2.2⟩

def images (i : Bool) : List V3 :=
  let p := place (corner i)
  [atPlace (rotX p),atPlace (rotY p),atPlace (rotZ p),
    atPlace (rotQuarter p),atPlace (rotThird p)]

def lanes (i : Bool) (u : V3 → Num4) : V3 → Num4 :=
  singleLap (singleLap (if i then u else singleLap u))

def edge (a b : ℤ) : Num4 := ⟨b,-a,0,0⟩

def shape (p : V3) (i : Bool) (z : Num4) : Num4 :=
  if p = corner i then z else ⟨0,0,0,0⟩

def apart (i : Bool) (F : JField) : Prop :=
  F (corner i) site ≠ zeroJ ∧ ∀ p ∈ images i, F p site = zeroJ

def outside (b : Bool) (j : Joint2) : Joint2 :=
  if b then (num (-1,0) j.1,zeroJ.2) else zeroJ

end Seeker.Persistence270

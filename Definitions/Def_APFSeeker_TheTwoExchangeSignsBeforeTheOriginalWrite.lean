/-
APF Foundation Ledger — private research, Seeker 267
name: APFSeeker_TheTwoExchangeSignsBeforeTheOriginalWrite
title: The two exchange signs are tested on the entire joint and separately on the opposed part
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, APFOne, Reference252, Home263 and Order264.
statement: The two exchange signs are tested on the entire joint and separately on the opposed part. Supplied original world and source. The source and native timing choices are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_ways_can_advance_from_the_only_occupied_pair_with_the_same_kept_data
import Theorems.Thm_APFSeeker_the_two_held_guards_and_the_actual_product_table_are_internal_at_first_contact

set_option autoImplicit false

namespace Seeker.Raw267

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

def definite (j : Joint2) : Prop := swapJ j = j ∨ swapJ j = joint (-1,0) j

def fieldSign (F : JField) : Prop :=
  (∀ p q, swapJ (F q p) = F p q) ∨
    (∀ p q, swapJ (F q p) = joint (-1,0) (F p q))

def here (x : Room) := x.1.2 site site

noncomputable def incoming (m : Memory) (t earlier : Bool) := six (start m t earlier)

def echo (j : Joint2) := fly (fly (onlyAtJ site site j)) site site

/-- The columns are written out in order. The heading is read from the
inside of the actual turned mark, before any grid write. -/
def rows (r : D) (t : Bool) : Joint2 :=
  let h := output (J r)
  if t then
    let v : Num4 := ⟨h.1,h.2,-h.1,-h.2⟩
    joint (8,0) (Home263.returnRows true (v,v))
  else
    let v : Num4 := ⟨h.1,h.2,h.1,h.2⟩
    joint (8,0) (Home263.returnRows false (v,⟨-h.1,-h.2,-h.1,-h.2⟩))

def reference (m : Memory) := unturned (localRing (src m))

def arrival (r : D) (t : Bool) := joint (0,-4) (rows r t)

end Seeker.Raw267

/-
APF Foundation Ledger — private research, Seeker 203
name: APFSeeker_TheJointAtTheOriginalHomeAndItsTwoRelayMembers
title: The two members of the incoming joint and their squared weights at the original home
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 202, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: The two members of the incoming joint and their squared weights at the original home. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoJointReadingsAfterTheIndividualArrivalsAreLost

set_option autoImplicit false

namespace Seeker.Joint203

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202

open APFSib.Undoing (splitA splitB)
open APFSib.Links (trueFrom)

def quiet (F : JField) := ∀ p q, (F p q).2 = blank

def part (f : Num4 → Num4) (u v : Joint2) : Joint2 :=
  (trueFrom (f u.1) (f v.1),trueFrom (f u.2) (f v.2))

noncomputable def member (e b a : Bool) := part (if a then splitA else splitB)
  ((entry e b).1.2 site site) ((entry e b).1.2 site north)

def jointValue (e : Bool) : Joint2 :=
  (if e then ⟨0,-256,256,0⟩ else blank,⟨512,0,0,512⟩)

def half (e : Bool) : Joint2 :=
  (if e then ⟨0,-128,128,0⟩ else blank,⟨256,0,0,256⟩)

def total (j : Joint2) := TurnRule3.weight j.1 + TurnRule3.weight j.2

end Seeker.Joint203

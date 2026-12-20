/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_three_distinct_joints_reach_the_same_service_cut_from_the_original_held_pair
title: The original settled service supplies three distinct choices of the held joint with one grid and book
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: The original settled service supplies three distinct choices of the held joint with one grid and book. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheThreeReachedJointsForTestingLossAndTheSimultaneousTurn

set_option autoImplicit false

namespace Seeker.Close318

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231
open Seeker.Meet317 Seeker.Loss318

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

theorem three (p : paid C hr x w s) :
    ∃ a b c : Local, atJoint C hr x s seedJ a ∧ atJoint C hr x s bothJ b ∧
      atJoint C hr x s otherJ c := by
  obtain ⟨a,y,u,g,m,n,_⟩ := sixteen p (true,true) (true,true)
  obtain ⟨b,z,v,h,i,j,_⟩ := sixteen p (false,true) (false,true)
  obtain ⟨c,r,l,t,f,q,_⟩ := sixteen p (true,false) (false,true)
  refine ⟨a,b,c,⟨y,u,g,?_⟩,⟨z,v,h,?_⟩,⟨r,l,t,?_⟩⟩
  · rw [Meet317.raw,m,n]
    rfl
  · rw [Meet317.raw,i,j]
    decide
  · rw [Meet317.raw,f,q]
    decide

theorem distinctions :
    seedJ ≠ bothJ ∧ seedJ ≠ otherJ ∧ bothJ ≠ otherJ ∧
    number false seedJ = number false bothJ ∧ number true seedJ ≠ number true bothJ ∧
    number false seedJ ≠ number false otherJ ∧ number true seedJ = number true otherJ := by
  decide

end Seeker.Close318

/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_the_paid_future_reads_each_stored_bit_without_spending_a_fourth_key
title: At equal grid and book the lit writes have identical paid futures exactly when all their wires agree
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: At equal grid and book the lit writes have identical paid futures exactly when all their wires agree. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheAdmittedChoicesOfWhichJointInformationToKeepAfterTheTwoPortExperiment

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

theorem test (p : Persistence307.paid C hr x w s) (j : Fin 18) :
    let u := Cells151.readCell (.inr j)
    InClass C gTwo x ⟨gTwo,w.append u⟩ ↔ bit s j = true := by
  intro u
  have cost : resource gTwo ⟨gTwo,u⟩ ⊆ keys := by
    change charge u ⊆ keys
    exact Cells151.cost (.inr j)
  have ex : (∃ z, Executes step u s z) ↔ bit s j = true :=
    ⟨fun ⟨z,hz⟩ => ((Cells151.readIff _ s z).mp hz).1,
      fun hx => ⟨s,(Cells151.readIff _ s s).mpr ⟨hx,rfl⟩⟩⟩
  rw [p.2.2.2.2.2 u,Finset.union_eq_left.mpr cost,ex]
  have base : calibration gTwo (charge w) ≤ cap C gTwo := p.2.1.2
  rw [p.2.2.2.1] at base
  exact and_iff_left base

end Seeker.Close318

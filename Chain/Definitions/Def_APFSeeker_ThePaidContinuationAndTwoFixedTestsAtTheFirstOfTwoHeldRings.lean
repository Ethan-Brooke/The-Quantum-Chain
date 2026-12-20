/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_ThePaidContinuationAndTwoFixedTestsAtTheFirstOfTwoHeldRings
title: The paid future and two fixed cell questions at the first held ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: The paid future and two fixed cell questions at the first held ring. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_turn_sharing_for_a_reading_of_the_reached_signs_is_exactly_dependence_on_the_joint_product
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends

set_option autoImplicit false

namespace Seeker.Product311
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
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

abbrev Local := Word Fr gTwo gTwo
def future (C : NNReal) (x : Room) (w : Local) (k : Ctx) (u : Word Fr gTwo k) : Prop :=
  InClass C gTwo x ⟨k,w.append u⟩
def probe (C : NNReal) (x : Room) (w : Local) (j : Fin 18) : Prop :=
  future C x w gTwo (cellTest90 j)

def agreesAtTwo (C : NNReal) (x y : Room) (w v : Local) : Prop :=
  (probe C x w 4 ↔ probe C y v 4) ∧ (probe C x w 8 ↔ probe C y v 8)

end Seeker.Product311

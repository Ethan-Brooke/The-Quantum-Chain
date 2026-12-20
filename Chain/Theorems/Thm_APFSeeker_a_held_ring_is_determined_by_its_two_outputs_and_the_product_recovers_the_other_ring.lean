/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_a_held_ring_is_determined_by_its_two_outputs_and_the_product_recovers_the_other_ring
title: Two output signs and the joint product determine both held ring states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: Two output signs and the joint product determine both held ring states. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ThePaidContinuationAndTwoFixedTestsAtTheFirstOfTwoHeldRings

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

open APFOccupant.HeldRing (H1 H2 H3 H4 held_iff)
open APFPaper5.K1.SideAndRing (St)

theorem rest (u v : APFPaper5.K1.SideAndRing.St) (a : held u) (b : held v)
    (h : (u.2 3,u.2 7) = (v.2 3,v.2 7)) : u = v := by
  rw [held_iff] at a b
  rcases a with rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl <;>
    first | rfl | exact absurd h (by decide +kernel)

theorem cancel (a b c : Signs) (h : times a b = times a c) : b = c :=
  (by decide +kernel : ∀ x y z : Signs, times x y = times x z → y = z) a b c h

theorem contents {s t : Room} (l : ∀ j, held (context89 s.2 j))
    (r : ∀ j, held (context89 t.2 j)) (p : reading s = reading t)
    (a : signAt s 0 = signAt t 0) : ∀ j, value (s.2.2 j) = value (t.2.2 j) := by
  rw [multiply,multiply,a] at p
  have b := cancel _ _ _ p
  have f := rest _ _ (l 0) (r 0) a
  have g := rest _ _ (l 1) (r 1) b
  intro j
  have hf := congrArg Prod.snd f
  have hg := congrArg Prod.snd g
  fin_cases j
  · exact congrArg Prod.fst f
  · exact congrFun hf 0
  · exact congrFun hf 1
  · exact congrFun hf 2
  · exact congrFun hf 3
  · exact congrFun hf 4
  · exact congrFun hf 5
  · exact congrFun hf 6
  · exact congrFun hf 7
  · exact congrArg Prod.fst g
  · exact congrFun hg 0
  · exact congrFun hg 1
  · exact congrFun hg 2
  · exact congrFun hg 3
  · exact congrFun hg 4
  · exact congrFun hg 5
  · exact congrFun hg 6
  · exact congrFun hg 7

end Seeker.Product311

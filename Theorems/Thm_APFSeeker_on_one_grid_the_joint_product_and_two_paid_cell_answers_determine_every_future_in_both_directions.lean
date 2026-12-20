/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_on_one_grid_the_joint_product_and_two_paid_cell_answers_determine_every_future_in_both_directions
title: Every paid continuation on the same grid agrees exactly for equal products and two equal probe answers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: Every paid continuation on the same grid agrees exactly for equal products and two equal probe answers. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_held_ring_is_determined_by_its_two_outputs_and_the_product_recovers_the_other_ring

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

theorem checked {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : paid C hr x w s) (j : Fin 18) :
    (probe C x w j ↔ value (s.2.2 j) = true) ∧
    charge (w.append (cellTest90 j)) = keys ∧
    (∀ ε, bill86 ε (w.append (cellTest90 j)) = 3*ε) := by
  have k : charge (w.append (cellTest90 j)) = keys := by
    rw [charge_append,p.2.2.2.1,Finset.union_eq_left.mpr (cellTestKeys90 j)]
  refine ⟨?_,k,Service097.priced97 _ k⟩
  have ok := p.2.1.2
  change calibration gTwo (charge w) ≤ cap C gTwo at ok
  rw [p.2.2.2.1] at ok
  have fit : calibration gTwo (charge (cellTest90 j)) ≤ cap C gTwo :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card (cellTestKeys90 j))) ok
  unfold probe future
  refine (p.2.2.2.2.2 (cellTest90 j)).trans (Iff.trans ?_ (cellTestRuns90 C s j))
  rw [Finset.union_eq_left.mpr (cellTestKeys90 j)]
  exact ⟨fun h => ⟨h.1,fit⟩,fun h => ⟨h.1,ok⟩⟩

theorem asked {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : paid C hr x w s) :
    (probe C x w 4 ↔ (signAt s 0).1 = true) ∧
    (probe C x w 8 ↔ (signAt s 0).2 = true) :=
  ⟨(checked p 4).1,(checked p 8).1⟩

theorem two {C : NNReal} {hr : Respects C} {x y s t : Room} {w v : Local}
    (p : paid C hr x w s) (q : paid C hr y v t) :
    agreesAtTwo C x y w v ↔ signAt s 0 = signAt t 0 := by
  rw [agreesAtTwo,(asked p).1,(asked q).1,(asked p).2,(asked q).2]
  constructor
  · exact fun h => Prod.ext (Bool.eq_iff_iff.mpr h.1) (Bool.eq_iff_iff.mpr h.2)
  · intro h
    rw [h]
    exact ⟨Iff.rfl,Iff.rfl⟩

theorem complete {C : NNReal} {hr : Respects C} {x y s t : Room} {w v : Local}
    (p : paid C hr x w s) (q : paid C hr y v t) (grid : s.1 = t.1) :
    future C x w = future C y v ↔ reading s = reading t ∧ agreesAtTwo C x y w v := by
  constructor
  · intro h
    have eq (u : Local) : InClass C gTwo x ⟨gTwo,w.append u⟩ ↔
        InClass C gTwo y ⟨gTwo,v.append u⟩ :=
      Iff.of_eq (congrFun (congrFun h gTwo) u)
    have keep := eq (checkWord (code s))
    rw [(guardPaid p _).1,(guardPaid q _).1,correct] at keep
    exact ⟨(keep.mp rfl).symm,eq _,eq _⟩
  · rintro ⟨h,e⟩
    have a := (two p q).mp e
    have ok : ReturnTest.agrees (g := gTwo) s t :=
      ⟨grid,fun i => (p.2.2.1.2.1 i).trans (q.2.2.1.2.1 i).symm,
        contents p.2.2.1.2.2 q.2.2.1.2.2 h a⟩
    funext k u
    exact propext (forwardSuffix p q ok u)

end Seeker.Product311

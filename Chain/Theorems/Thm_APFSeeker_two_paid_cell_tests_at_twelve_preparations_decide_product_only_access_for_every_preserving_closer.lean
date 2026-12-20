/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_two_paid_cell_tests_at_twelve_preparations_decide_product_only_access_for_every_preserving_closer
title: Exactly two paid cell questions at twelve turn comparisons characterize product-only access
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: Exactly two paid cell questions at twelve turn comparisons characterize product-only access. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_twelve_actual_turn_comparisons_are_equivalent_to_dependence_of_every_paid_future_on_the_product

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

theorem sampled {C : NNReal} {hr : Respects C} {x base : Room} {w : Local}
    (p : paid C hr x w base) (u : Local) (cl : closing C hr x base u) :
    onlyProduct C hr x base u ↔ samples C hr x base u (agreesAtTwo C x x) := by
  constructor
  · intro one a ne b
    have h : factors C hr x base u :=
      fun i j s t l r g f => (one i j s t l r g f).mpr
    obtain ⟨v,s,q,g,l,r,e⟩ := (twelve p u).mp h a ne b
    obtain ⟨z,hz,gz,_⟩ := cl _ _ (turnPaid q 0) g
    obtain ⟨y,hy,gy,_⟩ := cl _ _ (turnPaid q 1) g
    exact ⟨v,s,q,g,l,r,((complete hz hy (gz.trans gy.symm)).mp e).2⟩
  · intro test
    have h : factors C hr x base u := by
      apply (twelve p u).mpr
      intro a ne b
      obtain ⟨v,s,q,g,l,r,e⟩ := test a ne b
      obtain ⟨z,hz,gz,pz⟩ := cl _ _ (turnPaid q 0) g
      obtain ⟨y,hy,gy,py⟩ := cl _ _ (turnPaid q 1) g
      have same := pz.trans ((equalTurns s q.2.2.1.2.2).1.trans py.symm)
      exact ⟨v,s,q,g,l,r,(complete hz hy (gz.trans gy.symm)).mpr ⟨same,e⟩⟩
    intro i j s t l r g f
    obtain ⟨z,hz,gz,pz⟩ := cl i s l g
    obtain ⟨y,hy,gy,py⟩ := cl j t r f
    exact ⟨fun e => pz.symm.trans (((complete hz hy (gz.trans gy.symm)).mp e).1.trans py),
      h i j s t l r g f⟩

theorem noReversal {C : NNReal} {hr : Respects C} {x base : Room} {w u : Local}
    (p : paid C hr x w base) (h : factors C hr x base u) (back : Local) :
    ¬ ∀ j : Fin 2, future C x (((w.append (nativeWord j)).append u).append back) =
      future C x (w.append (nativeWord j)) := by
  intro recovers
  have e := h _ _ _ _ (turnPaid p 0) (turnPaid p 1) rfl rfl
    (equalTurns base p.2.2.1.2.2).1
  exact (splits p).2.2 ((recovers 0).symm.trans ((extend e back).trans (recovers 1)))

end Seeker.Product311

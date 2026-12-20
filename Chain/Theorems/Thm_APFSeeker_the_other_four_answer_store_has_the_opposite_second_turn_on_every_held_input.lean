/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_the_other_four_answer_store_has_the_opposite_second_turn_on_every_held_input
title: The exchange before storage retains four paid answers with the opposite second turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: The exchange before storage retains four paid answers with the opposite second turn. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_free_exchange_before_the_store_reads_the_other_sheet_at_the_original_whole_price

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

theorem signed (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    opposite (after 0 s) = quarter (opposite s) ∧
    opposite (after 1 s) = -quarter (opposite s) ∧
    opposite (after 0 s) ≠ opposite (after 1 s) := by
  rw [reflectedSigns,reflectedSigns,reflectedSigns,
    signTurn s h 0,signOther s 0 1 (by decide),signOther s 1 0 (by decide),signTurn s h 1]
  exact (by decide +kernel : ∀ a b : Signs,
    times (spin a) (swapSigns b) = quarter (times a (swapSigns b)) ∧
    times a (swapSigns (spin b)) = -quarter (times a (swapSigns b)) ∧
    times (spin a) (swapSigns b) ≠ times a (swapSigns (spin b))) (signAt s 0) (signAt s 1)

theorem fourOther {C : NNReal} {hr : Respects C} {x base : Room} {w : Local}
    (p : paid C hr x w base) :
    fourProfiles C hr x base mirrorStore ∧
    (∃ W : Signs → Local, (∀ a, ∃ (v : Local) (s : Room), paid C hr x v s ∧
      s.1 = base.1 ∧ W a = v.append mirrorStore ∧ paid C hr x (W a) (reflected s)) ∧
      ∀ a b, future C x (W a) = future C x (W b) ↔ a = b) ∧
    ¬ factors C hr x base mirrorStore := by
  have pick (a : Signs) : ∃ (v : Local) (z : Room), paid C hr x v z ∧
      z.1 = base.1 ∧ opposite z = decode a := by
    obtain ⟨b,h⟩ := fill a (false,false)
    obtain ⟨v,z,q,g,l,r,_⟩ := sixteen p (false,false) (swapSigns b)
    exact ⟨v,z,q,g,by rw [reflectedSigns,l,r]; exact h⟩
  choose W z spec using pick
  refine ⟨⟨fun a => (W a).append mirrorStore,?_⟩,⟨fun a => (W a).append mirrorStore,?_,?_⟩,?_⟩
  · intro v s q g
    obtain ⟨r,f,o⟩ := spec (code (Receiver311.moved s))
    exact ⟨_,(mirrorIff q r (g.trans f.symm)).mpr ((correct _).symm.trans o.symm)⟩
  · intro a
    exact ⟨W a,z a,(spec a).1,(spec a).2.1,rfl,(mirrorPaid (spec a).1).1⟩
  · intro a b
    obtain ⟨l,g,e⟩ := spec a
    obtain ⟨r,f,d⟩ := spec b
    exact (mirrorIff l r (g.trans f.symm)).trans (by rw [e,d,Keep233.injective.eq_iff])
  · intro h
    have a := turnPaid p 0
    have b := turnPaid p 1
    have e := h _ _ _ _ a b rfl rfl (equalTurns base p.2.2.1.2.2).1
    exact (signed base p.2.2.1.2.2).2.2 ((mirrorIff a b rfl).mp e)

end Seeker.Product311

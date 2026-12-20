/-
APF Foundation Ledger — private research, Seeker 233
name: APFSeeker_all_four_joint_answers_are_reached_and_the_old_separator_stops_separating
title: All four products have witnesses from one launch and the old paid separator distinguishes only before compression
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 569, K4 row 2272 and Seeker 232.
statement: All four products have witnesses from one launch and the old paid separator distinguishes only before compression.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Theorems.Thm_APFSeeker_one_fixed_word_cannot_merge_both_addressed_turns_and_separate_the_idle_case
import Theorems.Thm_APFSeeker_after_one_fixed_wire_the_whole_paid_future_classifies_exactly_the_joint_product

set_option autoImplicit false

namespace Seeker.Keep233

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

theorem rotate (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    code (after 0 s) = (!(code s).2,(code s).1) := by
  have e : reading (after 0 s) = ⟨-(reading s).im,(reading s).re⟩ := by
    have a : joint (after 0 s).2 = knockFirst (joint s.2) := (pairAction _ h).1
    unfold reading
    rw [a]
    ext <;> simp [knockFirst,productReading] <;> ring
  apply injective
  rw [correct,e,← correct s]
  generalize code s = u
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem four (a u : Signs) :
    u = a ∨ u = (!a.2,a.1) ∨ u = (!a.1,!a.2) ∨ u = (a.2,!a.1) := by
  rcases a with ⟨b,c⟩
  rcases u with ⟨d,e⟩
  cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem allFour {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (u : Signs) :
    ∃ (v : Word Fr gTwo gTwo) (t : Room), t.1 = s.1 ∧ paid C hr x v t ∧ reading t = decode u ∧
      paid C hr x (v.append (storeWord none)) (stored none t) ∧
      reading (stored none t) = decode u ∧
      paid C hr x (v.append (offer u)) (stored (some u) t) ∧
      reading (stored (some u) t) = decode u := by
  have q := turnPaid p 0
  have r := turnPaid q 0
  have a := rotate s p.2.2.1.2.2
  have b := rotate (after 0 s) q.2.2.1.2.2
  have c := rotate (after 0 (after 0 s)) r.2.2.1.2.2
  rw [a] at b
  rw [b] at c
  have reach : ∃ (v : Word Fr gTwo gTwo) (t : Room), t.1 = s.1 ∧ paid C hr x v t ∧ u = code t := by
    rcases four (code s) u with h|h|h|h
    · exact ⟨w,s,rfl,p,h⟩
    · exact ⟨_,after 0 s,rfl,q,h.trans a.symm⟩
    · exact ⟨_,after 0 (after 0 s),rfl,r,h.trans b.symm⟩
    · exact ⟨_,after 0 (after 0 (after 0 s)),rfl,turnPaid r 0,h.trans (by simpa using c.symm)⟩
  obtain ⟨v,t,g,pv,rfl⟩ := reach
  obtain ⟨f,d⟩ := fixedPaid pv
  obtain ⟨_,y,e⟩ := uniqueOffer pv
  exact ⟨v,t,g,pv,(correct t).symm,f,d.trans (correct t).symm,y,e.trans (correct t).symm⟩



theorem earlySame (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    reading (earlyRoom s 0) = reading (earlyRoom s 1) :=
  (cuts s h).2.2.2.2.2.1

theorem sameBase (s : Room) (k : Fin 2) : (earlyRoom s k).1 = s.1 := rfl

theorem afterProbe {C : NNReal} {hr : Respects C} {x s : Room}
    (p : paid C hr x serveThenSettle89 s) :
    ∀ (k : Ctx) (v : Word Fr gTwo k),
      InClass C gTwo x ⟨k,((early 0).append (storeWord none)).append v⟩ ↔
      InClass C gTwo x ⟨k,((early 1).append (storeWord none)).append v⟩ :=
  (quotient (route p 0).2.2.1 (route p 1).2.2.1
    ((sameBase s 0).trans (sameBase s 1).symm)).mpr (earlySame s p.2.2.1.2.2)

end Seeker.Keep233

/-
name: APFAuditor_on_the_original_trial_the_native_exchange_put_between_the_two_members_knocks_gives_the_product_and_put_after_them_keeps_all_sixteen_pairs_at_one_price
title: On the original trial the native exchange put between the two members' knocks gives the product, and put after them keeps all sixteen pairs, at one price
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 237, 21 December 2026, Closet auditor/237, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. rightIff, executeRelay, relayAnswer, hinge: it runs; and whether the classes come out is seen by two questions before the second member's knocks begin.
 2. exchangeActs, exchangeRouting, exchangeDirect: the original exchange word is such a rewiring and crosses.
 3. beforeAfter: put early, its paid futures are those of both blocks in a row on one ring. Put late, no two of the sixteen are the same. Same keys, same grid, and three units each.
note: In the early order one state is carried to a free ring before the next input. That this is what happens when two occupants meet is not said, and is the premise. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TheRelayOfTheFirstMembersSettingBeforeTheSecondsKnocksOnTheOriginalTrial
import Theorems.Thm_APFAuditor_if_the_first_members_knocks_are_given_then_a_fixed_rewiring_and_then_the_seconds_the_classes_of_the_product_come_out_exactly_when_the_first_reaches_the_second_ring
import Definitions.Def_APFAuditor_AFixedRewiringPutBetweenTheTwoMembersKnocks

set_option autoImplicit false

namespace Seeker.Audit237

open Seeker.Cancel321

open Seeker.Effects321 Seeker.Duty321

open Seeker.Trial320

open Seeker.Other319 (mirror lead)

open Seeker.Serial319 (fine doubleRoom doubleWord)

open Seeker.Pack320 Seeker.Meet317

open Seeker.Close318

open APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316

open Seeker.Reuse116 (remaining)

open Seeker.Families090 (cellTest90)

open Astra.RecordRefinement316 Astra.Apparatus316

open APFSib.JointSheets

open Seeker.Frame194 (swapCtx exchangeRoom)

variable {t : Room} {v : Offer}

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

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

variable {y : Room}

open Whole335 Cycle326 Contact326

open Audit236

variable {u : Offer} {F : Receiver}

open Seeker.Fifth321 (oldBit)

open Seeker.Void318

theorem rightIff (p : paid C hr x w s) (q : paid C hr x v t) :
    rightReads C x w v ↔ signAt s 1 = signAt t 1 := by
  have k (i : Fin 18) :
      (lit C x w i ↔ lit C x v i) ↔ value (s.2.2 i) = value (t.2.2 i) := by
    have a := (atCut p.1 p.2.1 (by rw [p.2.2.2.1]) i).1
    have b := (atCut q.1 q.2.1 (by rw [q.2.2.2.1]) i).1
    exact ⟨fun h => Bool.eq_iff_iff.mpr (a.symm.trans (h.trans b)),
      fun h => a.trans ((Bool.eq_iff_iff.mp h).trans b.symm)⟩
  rw [rightReads,k,k]
  exact ⟨fun e => Prod.ext e.1 e.2,fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩⟩

theorem executeRelay (p : paid C hr x w s) (r : patternOf s = rest)
    (h : acts C hr x s u F) (a : Pattern) :
    ∃ y, paid C hr x (relay w u a) y ∧ y.1 = s.1 ∧ patternOf y = mid F a := by
  obtain ⟨d,g,e⟩ := Feed335.turns p (Six335.count a.1)
  have f : signAt s 0 = base := congrArg Prod.fst r
  have b : signAt s 1 = base := congrArg Prod.snd r
  rw [f,b,Feed335.place] at e
  obtain ⟨t,k,l,j⟩ := h d g
  rw [e] at j
  obtain ⟨o,i,n⟩ := Run326.alone k (Six335.count a.2)
  exact ⟨_,o,i.trans l,n.trans (congrArg (fun a' : Pattern => (a'.1,advance a.2 a'.2)) j)⟩

theorem relayAnswer (p : paid C hr x w s) (r : patternOf s = rest)
    (h : acts C hr x s u F) (a b : Pattern) :
    remaining C x (relay w u a) = remaining C x (relay w u b) ↔ mid F a = mid F b := by
  obtain ⟨_,d,g,e⟩ := executeRelay p r h a
  obtain ⟨_,k,l,j⟩ := executeRelay p r h b
  exact ⟨fun t => e.symm.trans ((Held320.recoverPattern d k t).trans j),
    fun t => (Held320.samePattern d k (g.trans l.symm) (e.trans (t.trans j.symm))).2.1⟩

theorem hinge (p : paid C hr x w s) (r : patternOf s = rest)
    (h : acts C hr x s u F) (q : routing F) :
    (jointAt C x (relay w u) ↔
      ¬ rightReads C x (relay w u (Cycle326.one,base)) (relay w u rest)) ∧
    ¬ jointAt C x (together w u) := by
  have j : jointAt C x (relay w u) ↔ exactPairs (mid F) := by
    unfold jointAt exactPairs
    simp only [relayAnswer p r h]
  obtain ⟨_,i,_,a⟩ := executeRelay p r h (Cycle326.one,base)
  obtain ⟨_,k,_,b⟩ := executeRelay p r h rest
  have c : signAt _ 1 = (F (Cycle326.one,base)).2 := congrArg Prod.snd a
  have d : signAt _ 1 = (F rest).2 := congrArg Prod.snd b
  have l : ¬ exactPaid C x w u := fun e => late F q.1 ((exactIff p r h).mp e)
  refine ⟨?_,l⟩
  rw [j,routed F q,rightIff i k,c,d]
  rfl

theorem exchangeActs : acts C hr x s Frame194.exchangeWord Prod.swap := by
  intro v t p g
  refine ⟨exchangeRoom t,exchangePaid p,g,?_⟩
  simp only [patternOf,signAt,(swapCtx _).1,(swapCtx _).2,Prod.swap_prod_mk]

theorem exchangeRouting : routing Prod.swap :=
  ⟨fun _ _ e => congrArg Prod.swap e,fun _ => rfl,Or.inr (fun _ => rfl),Or.inl (fun _ => rfl)⟩

theorem exchangeDirect (a : Pattern) : mid Prod.swap a = direct a := by
  rcases a with ⟨⟨i,j⟩,k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem beforeAfter (p : paid C hr x w s) (r : patternOf s = rest) :
    let u := Frame194.exchangeWord
    jointAt C x (relay w u) ∧ ¬ jointAt C x (together w u) ∧
    ¬ rightReads C x (relay w u (Cycle326.one,base)) (relay w u rest) ∧
    (∀ a b, remaining C x (together w u a) = remaining C x (together w u b) ↔ a = b) ∧
    ∀ a, remaining C x (relay w u a) = remaining C x (line w a) ∧
      ∃ t y, paid C hr x (relay w u a) t ∧ paid C hr x (together w u a) y ∧
        t.1 = y.1 ∧ charge (relay w u a) = charge (together w u a) ∧
        (∀ D : APFOne.Dist gTwo, D.val t = D.val y) ∧
        (∀ ε : NNReal, bill86 ε (relay w u a) = 3 * ε ∧ bill86 ε (together w u a) = 3 * ε) := by
  intro u
  have h : acts C hr x s u Prod.swap := exchangeActs
  have each (a : Pattern) : remaining C x (relay w u a) = remaining C x (line w a) := by
    obtain ⟨_,i,g,e⟩ := executeRelay p r h a
    obtain ⟨_,k,l,j⟩ := serial p r a
    exact (Held320.samePattern i k (g.trans l.symm) (e.trans ((exchangeDirect a).trans j.symm))).2.1
  have pos : jointAt C x (relay w u) := by
    intro a b
    rw [each a,each b]
    exact lineClasses p r a b
  have c := hinge p r h exchangeRouting
  refine ⟨pos,c.2,c.1.mp pos,fun a b => (equivalent p r h a b).trans
    ⟨fun e => exchangeRouting.1 e,congrArg Prod.swap⟩,fun a => ?_⟩
  obtain ⟨t,i,g,_⟩ := executeRelay p r h a
  obtain ⟨y,k,l,_⟩ := ends p r h a
  obtain ⟨m,n,_⟩ := Floor336.tie.{0} i k
  exact ⟨each a,t,y,i,k,g.trans l.symm,m,Count337.listed i k (g.trans l.symm),n⟩

end Seeker.Audit237

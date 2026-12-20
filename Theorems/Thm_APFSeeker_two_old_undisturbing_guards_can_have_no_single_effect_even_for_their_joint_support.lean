/-
APF Foundation Ledger — private research, Seeker 315
name: APFSeeker_two_old_undisturbing_guards_can_have_no_single_effect_even_for_their_joint_support
title: Two consecutive bare guards exclude both orthogonal controls while passing the original aligned room
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and Seeker 314 and master 76103a2.
statement: Two consecutive bare guards exclude both orthogonal controls while passing the original aligned room. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_blocked_physical_controls_fix_every_compatible_binary_effect

set_option autoImplicit false

namespace Seeker.Serial315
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

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)
open APFSib.TheFarEndOnTallies APFSib.K2OnTallies APFOccupant.RingWordsSpread Matrix
open APFSib.K2Readout (state)
open APFOccupant.RingWords (toCN)
open scoped ComplexOrder

open Seeker.Prediction312 APFSib.TheFarEndAtTheEnds
open APFMark.Inside (signZ drawCell)

open Seeker.Odds313

open Seeker.Refine314

variable {C : NNReal} {hr : Respects C} {x s y z : Room} {w v : Offer}

theorem bothOld (hc : 1 ≤ C) (p : paid C hr x w s) (r d : Room) :
    remaining C x w ⟨gTwo,(ask r).append (ask d)⟩ ↔
    0 < chance s (screen r) ∧ 0 < chance s (screen d) := by
  have first : remaining C x w ⟨gTwo,(ask r).append (ask d)⟩ →
      remaining C x w ⟨gTwo,ask r⟩ := by
    intro h
    obtain ⟨t,run⟩ := (p.2.2.2.2.2 _).mp h |>.1
    obtain ⟨z,a,_⟩ := (executes_append step (ask r) (ask d) s t).mp run
    exact (paidTest hc p _).2.2.1.mpr ((executes s _).mp ⟨z,a⟩)
  rw [← native hc p r,← native hc p d]
  by_cases h : remaining C x w ⟨gTwo,detector (patternOf r)⟩
  · rw [and_iff_right h]
    have eq := (success hc p r h).2.2.2
    exact (show remaining C x w ⟨gTwo,(ask r).append (ask d)⟩ ↔
      remaining C x (w.append (ask r)) ⟨gTwo,ask d⟩ by
        change InClass C gTwo x ⟨gTwo,w.append _⟩ ↔ InClass C gTwo x ⟨gTwo,(w.append _).append _⟩
        rw [Word.append_assoc]).trans (by rw [eq]; rfl)
  exact iff_of_false (fun z => h (first z)) (fun z => h z.1)

theorem bareFails (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let t := after 0 s
    let b := w.append (nativeWord 0)
    let c := (b.append (nativeWord 0)).append (nativeWord 0)
    let u := (ask t).append (ask (opposite t))
    paid C hr x b t ∧ paid C hr x c (opposite t) ∧
    paid C hr x (w.append u) (result (opposite t) (result t s)) ∧
    ¬ remaining C x b ⟨gTwo,u⟩ ∧ ¬ remaining C x c ⟨gTwo,u⟩ ∧
    ¬ ∃ A : Mx 2, valid A ∧
      (remaining C x w ⟨gTwo,u⟩ ↔ 0 < chance s A) ∧
      (remaining C x b ⟨gTwo,u⟩ ↔ 0 < chance t A) ∧
      (remaining C x c ⟨gTwo,u⟩ ↔ 0 < chance (opposite t) A) := by
  intro t b c u
  have j : paid C hr x b t := turnPaid p 0
  have k : paid C hr x c (opposite t) := turnPaid (turnPaid j 0) 0
  obtain ⟨_,a,d,_⟩ := signature hc p l r
  obtain ⟨y0,_,_,eq⟩ := success hc p t a
  have ok : paid C hr x (w.append u) (result (opposite t) (result t s)) := by
    unfold u
    rw [← Word.append_assoc]
    exact (success hc y0 (opposite t) (by rw [eq]; exact d)).1
  have no {z : Room} : ¬ 0 < chance z (screen z) := by
    rw [← halved]
    exact not_lt.mpr (le_of_eq (compatible (received z)).2)
  have e : ¬ remaining C x b ⟨gTwo,u⟩ :=
    fun h => no ((bothOld hc j t (opposite t)).mp h).1
  have f : ¬ remaining C x c ⟨gTwo,u⟩ :=
    fun h => no ((bothOld hc k t (opposite t)).mp h).2
  refine ⟨j,k,ok,e,f,?_⟩
  rintro ⟨A,h,o,g,i⟩
  have dead (z : Room) (v : ¬ 0 < chance z A) : A * ray (received z) = 0 :=
    kills h _ ((halved z _).trans (le_antisymm (not_lt.mp v)
      (by rw [← halved]; exact (stateBounds (received z) h).1)))
  have h1 := dead t (fun pos => e (g.mpr pos))
  have h2 := dead (opposite t) (fun pos => f (i.mpr pos))
  rw [target j,screen,mul_sub,mul_one,h1,sub_zero] at h2
  have q := o.mp ok.2.1
  rw [h2,← halved,map_zero] at q
  exact lt_irrefl _ q

end Seeker.Serial315

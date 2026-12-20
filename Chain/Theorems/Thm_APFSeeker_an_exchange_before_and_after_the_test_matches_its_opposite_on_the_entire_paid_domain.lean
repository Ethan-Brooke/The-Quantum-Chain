/-
APF Foundation Ledger — private research, Seeker 314
name: APFSeeker_an_exchange_before_and_after_the_test_matches_its_opposite_on_the_entire_paid_domain
title: A conjugate of one test agrees with its opposite on admission and every paid future for every live input
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and master 76103a2.
statement: A conjugate of one test agrees with its opposite on admission and every paid future for every live input. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_physical_exchange_swaps_the_binary_guards_and_fixes_the_incoming_paid_preparation

set_option autoImplicit false

namespace Seeker.Refine314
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

open Seeker.Frame194 (exchangeWord exchangeRoom swapCtx exchangeCost exchangeRuns)
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

theorem conjugate (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    {y z : Room} {v : Offer} (q : paid C hr y v z) :
    let t := after 0 s
    let u := v.append (ask (opposite t))
    let k := v.append exchangeWord
    let j := k.append (ask t)
    let f := j.append exchangeWord
    (InClass C gTwo y ⟨gTwo,u⟩ ↔ InClass C gTwo y ⟨gTwo,f⟩) ∧
    (InClass C gTwo y ⟨gTwo,u⟩ →
      paid C hr y u (result (opposite t) z) ∧
      paid C hr y f (exchangeRoom (result t (exchangeRoom z)))) ∧
    remaining C y u = remaining C y f := by
  intro t u k j f
  have eq : remaining C y k ⟨gTwo,ask t⟩ ↔ remaining C y v ⟨gTwo,ask (opposite t)⟩ :=
    (binarySwap hc p l r q).2.1
  by_cases go : remaining C y v ⟨gTwo,ask (opposite t)⟩
  · have a := success hc q (opposite t) go
    have b := success hc (exchange q) t (eq.mpr go)
    have c := exchange b.1
    refine ⟨iff_of_true go c.2.1,fun _ => ⟨a.1,c⟩,a.2.2.2.trans ?_⟩
    have h : context89 (result t (exchangeRoom z)).2 = context89 (exchangeRoom z).2 := b.2.1
    apply identical q c rfl
    · unfold signAt
      rw [(swapCtx _).1,h,(swapCtx z).2]
    · unfold signAt
      rw [(swapCtx _).2,h,(swapCtx z).1]
  · have no := (paidTest hc q (patternOf (opposite t))).2.2.2.2 go
    have no' := (paidTest hc (exchange q) (patternOf t)).2.2.2.2 (mt eq.mp go)
    have stop (i : Ctx) (a : Word Fr gTwo i) :
        ¬ InClass C gTwo y ⟨i,j.append a⟩ := by
      intro ok
      unfold j at ok
      rw [Word.append_assoc] at ok
      obtain ⟨b,run⟩ := ((exchange q).2.2.2.2.2 _).mp ok |>.1
      obtain ⟨d,run',_⟩ := (executes_append step (ask t) a _ b).mp run
      exact no' ⟨d,run'⟩
    refine ⟨iff_of_false go (stop gTwo exchangeWord),fun ok => (go ok).elim,?_⟩
    funext a
    rcases a with ⟨i,a⟩
    change InClass C gTwo y ⟨i,u.append a⟩ = InClass C gTwo y ⟨i,f.append a⟩
    unfold u f
    rw [Word.append_assoc,Word.append_assoc]
    apply propext
    refine iff_of_false ?_ (stop i (exchangeWord.append a))
    intro ok
    obtain ⟨b,run⟩ := (q.2.2.2.2.2 _).mp ok |>.1
    obtain ⟨d,run',_⟩ := (executes_append step (ask (opposite t)) a _ b).mp run
    exact no ⟨d,run'⟩

end Seeker.Refine314

/-
APF Foundation Ledger — private research, Seeker 314
name: APFSeeker_one_real_exchange_fixes_the_untouched_outcome_and_reverses_the_two_distinct_tags
title: The unaltered question stays fixed and the marked alternatives swap on the original paid profiles
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and master 76103a2.
statement: The unaltered question stays fixed and the marked alternatives swap on the original paid profiles. The original world is supplied. The conditions on physical readings are explicit.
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

theorem onOffers (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let t := after 0 s
    let v := w.append (ask t)
    let m := w.append (ask (opposite t))
    let k := fun i => w.append (tag t i)
    let z := result t s
    let y := result (opposite t) s
    paid C hr x m y ∧ paid C hr x v z ∧
    remaining C x m = remaining C x w ∧ remaining C x v = remaining C x w ∧
    paid C hr x (w.append exchangeWord) (exchangeRoom s) ∧
    remaining C x (w.append exchangeWord) = remaining C x w ∧
    paid C hr x (m.append exchangeWord) (exchangeRoom y) ∧
    remaining C x (m.append exchangeWord) = remaining C x m ∧
    (∀ i, paid C hr x ((k i).append exchangeWord) (exchangeRoom (after i z))) ∧
    remaining C x ((k 0).append exchangeWord) = remaining C x (k 1) ∧
    remaining C x ((k 1).append exchangeWord) = remaining C x (k 0) ∧
    ¬ ∃ u : Offer, Executes step u z (after 0 z) ∧ Executes step u z (after 1 z) := by
  intro t v m k z y
  obtain ⟨_,a,b,ends,diff,_⟩ := signature hc p l r
  have left := success hc p t a
  have right := success hc p (opposite t) b
  have sym := l.trans r.symm
  have same (q : Room) (e : context89 q.2 = context89 s.2) :
      signAt q 0 = signAt q 1 := by
    unfold signAt
    rw [e]
    exact sym
  have atZ := swap left.1 (same z left.2.1)
  refine ⟨right.1,left.1,right.2.2.2,left.2.2.2,exchange p,(swap p sym).1,
    exchange right.1,(swap right.1 (same y right.2.1)).1,fun i => exchange (ends i),?_,?_,?_⟩
  · simpa only [k,tag,Word.append_assoc] using atZ.2.1
  · simpa only [k,tag,Word.append_assoc] using atZ.2.2
  · rintro ⟨u,e,f⟩
    have eq := uniqueEnd u e f
    exact diff (samePaid (ends 0) (ends 1) (congrArg (InClass C gTwo) eq))

end Seeker.Refine314

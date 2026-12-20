/-
APF Foundation Ledger — private research, Seeker 314
name: APFSeeker_a_successful_relative_sign_test_leaves_every_original_charged_continuation_unchanged
title: Successful reference words preserve the live task and every subsequent paid answer including the spent keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and master 76103a2.
statement: Successful reference words preserve the live task and every subsequent paid answer including the spent keys. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_AnUnalteredReferenceAndTwoWaysOfContinuingItsAlternative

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

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

theorem samePaid {y t : Room} {v : Offer} (p : paid C hr x w s)
    (q : paid C hr y v t) (eq : InClass C gTwo s = InClass C gTwo t) :
    remaining C x w = remaining C y v := by
  funext z
  rcases z with ⟨k,u⟩
  change InClass C gTwo x ⟨k,w.append u⟩ = InClass C gTwo y ⟨k,v.append u⟩
  apply propext
  rw [p.2.2.2.2.2,q.2.2.2.2.2]
  have lift : calibration gTwo (keys ∪ charge u) ≤ cap C gTwo →
      calibration gTwo (charge u) ≤ cap C gTwo :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right))
  constructor
  · rintro ⟨a,b⟩
    have ok : InClass C gTwo s ⟨k,u⟩ := ⟨a,lift b⟩
    rw [eq] at ok
    exact ⟨ok.1,b⟩
  · rintro ⟨a,b⟩
    have ok : InClass C gTwo t ⟨k,u⟩ := ⟨a,lift b⟩
    rw [← eq] at ok
    exact ⟨ok.1,b⟩

theorem success (hc : 1 ≤ C) (p : paid C hr x w s) (r : Room)
    (go : remaining C x w ⟨gTwo,ask r⟩) :
    paid C hr x (w.append (ask r)) (result r s) ∧
    context89 (result r s).2 = context89 s.2 ∧
    InClass C gTwo (result r s) = InClass C gTwo s ∧
    remaining C x (w.append (ask r)) = remaining C x w := by
  have a := paidTest hc p (patternOf r)
  obtain ⟨full,eq⟩ := a.2.2.2.1 go
  have agree := (intact s _ p.2.2.1.2.1 (a.2.2.1.mp go)).2
  have ctx : context89 (result r s).2 = context89 s.2 := contexts agree.2.2
  have q : paid C hr x (w.append (ask r)) (result r s) := by
    refine ⟨full.1,full.2.1,⟨full.2.2.1,?_,?_⟩,full.2.2.2⟩
    · exact fun i => (agree.2.1 i).trans (p.2.2.1.2.1 i)
    · rw [ctx]
      exact p.2.2.1.2.2
  exact ⟨q,ctx,eq,samePaid q p eq⟩

end Seeker.Refine314

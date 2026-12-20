/-
APF Foundation Ledger — private research, Seeker 314
name: APFSeeker_the_original_exchange_interchanges_the_two_possible_endings_at_the_symmetric_cut
title: On equal initial signs the same physical exchange fixes the common profile and interchanges the two tagged profiles
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and master 76103a2.
statement: On equal initial signs the same physical exchange fixes the common profile and interchanges the two tagged profiles. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_live_branch_can_be_continued_and_the_two_continuations_have_detectably_different_paid_futures
import Theorems.Thm_APFSeeker_a_wire_exchanges_the_two_original_interiors_and_the_second_knock_finishes_the_frame
import Theorems.Thm_APFSeeker_on_the_settled_sector_two_crossings_of_both_signs_force_the_whole_continuation_profile_back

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

theorem exchange (p : paid C hr x w s) :
    paid C hr x (w.append exchangeWord) (exchangeRoom s) := by
  refine appendPaid p _ (exchangeRuns s) ⟨?_,p.2.2.1.2.1,?_⟩ exchangeCost
  · exact Sheet222.taskWith C hr s _ p.2.2.1.1 p.2.2.1.2.1
  · intro j
    fin_cases j
    · change held (context89 (exchangeRoom s).2 0)
      rw [(swapCtx s).1]
      exact p.2.2.1.2.2 1
    · change held (context89 (exchangeRoom s).2 1)
      rw [(swapCtx s).2]
      exact p.2.2.1.2.2 0

theorem identical {y t : Room} {v : Offer} (p : paid C hr x w s) (q : paid C hr y v t)
    (g : s.1 = t.1) (a : signAt s 0 = signAt t 0) (b : signAt s 1 = signAt t 1) :
    remaining C x w = remaining C y v := by
  have z : ∀ i, signAt s i = signAt t i := by
    intro i
    fin_cases i
    · exact a
    · exact b
  have h := Profile186.cells s t fun i => Reentry303.heldExt _ _
    (q.2.2.1.2.2 i) (p.2.2.1.2.2 i) (congrArg Prod.fst (z i)) (congrArg Prod.snd (z i))
  exact samePaid p q (ReturnTest.agree_gives_same_profile C s t
    ⟨g,fun i => (p.2.2.1.2.1 i).trans (q.2.2.1.2.1 i).symm,h⟩)

theorem swap (p : paid C hr x w s) (same : signAt s 0 = signAt s 1) :
    let k := fun i => w.append (nativeWord i)
    remaining C x (w.append exchangeWord) = remaining C x w ∧
    remaining C x ((k 0).append exchangeWord) = remaining C x (k 1) ∧
    remaining C x ((k 1).append exchangeWord) = remaining C x (k 0) := by
  intro k
  have a (t : Room) : signAt (exchangeRoom t) 0 = signAt t 1 := by
    unfold signAt
    rw [(swapCtx t).1]
  have b (t : Room) : signAt (exchangeRoom t) 1 = signAt t 0 := by
    unfold signAt
    rw [(swapCtx t).2]
  have h := p.2.2.1.2.2
  refine ⟨identical (exchange p) p rfl ((a s).trans same.symm) ((b s).trans same),
    identical (exchange (turnPaid p 0)) (turnPaid p 1) rfl ?_ ?_,
    identical (exchange (turnPaid p 1)) (turnPaid p 0) rfl ?_ ?_⟩
  · rw [a,signOther _ 0 1 (by decide),signOther _ 1 0 (by decide),same]
  · rw [b,signTurn _ h,signTurn _ h,same]
  · rw [a,signTurn _ h,signTurn _ h,same]
  · rw [b,signOther _ 1 0 (by decide),signOther _ 0 1 (by decide),same]

end Seeker.Refine314

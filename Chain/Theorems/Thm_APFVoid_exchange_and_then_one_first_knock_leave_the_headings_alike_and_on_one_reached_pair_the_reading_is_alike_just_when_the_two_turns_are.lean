/-
name: APFVoid_exchange_and_then_one_first_knock_leave_the_headings_alike_and_on_one_reached_pair_the_reading_is_alike_just_when_the_two_turns_are
title: Exchange and then one first knock leave the headings alike, and on one reached pair the reading is alike just when the two turns are
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange the two members and then knock the first, Closet 8c27fc359, void/exchange-mates-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 From any paid run of the original service.
 1. starts, signs, sameHead: with the members exchanged or not, and the first knocked or not, each is a paid run, and the exchanged and unexchanged heads agree.
 2. sampleTest: for an additive reading that respects exchange, where only nought doubles to nought, one pair of arrays read alike just when the two
    members turn alike on every array.
 3. flagCriterion, count: the sign of the top left entry is kept through exchange and a first knock in eight of the sixteen settings.
note: Uses the Seeker's exchange. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheFirstMemberKnockedOrNotWhetherTheTwoTopSignsAgreeAndTheReachedPair
import Theorems.Thm_APFVoid_the_heading_wire_leaves_exactly_four_cases_and_from_the_original_launch_the_keeper_still_leaves_the_two_sums_apart
import Theorems.Thm_APFVoid_a_reading_that_respects_exchange_reads_the_two_members_turns_alike_just_when_one_first_knock_keeps_exchanged_pairs_alike

set_option autoImplicit false

namespace Astra.ExchangeMates316

open LawsOfForm APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead runAt wireAt see raw port valNum)

open Seeker.Frame194 (exchangeRoom exchangeWord swapCtx)

open APFSib.JointSheets APFSib.TwoSums

open Astra.SumKeeper316 Astra.SumDetector316

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem starts (p : paid C hr x w s) (d : Bool) :
    paid C hr x (before w d) (first d s) ∧
    paid C hr x (before (w.append exchangeWord) d) (first d (exchangeRoom s)) := by
  have q := Seeker.Refine314.exchange p
  cases d
  · exact ⟨p,q⟩
  · exact ⟨turnPaid p 0,turnPaid q 0⟩

theorem signs (p : paid C hr x w s) (d : Bool) :
    let a := signAt s 0
    let b := signAt s 1
    let u := first d s
    let v := first d (exchangeRoom s)
    (signAt u 0 = moved d a ∧ signAt u 1 = b) ∧
      signAt v 0 = moved d b ∧ signAt v 1 = a := by
  have l : signAt (exchangeRoom s) 0 = signAt s 1 := by
    unfold signAt; rw [(swapCtx s).1]
  have r : signAt (exchangeRoom s) 1 = signAt s 0 := by
    unfold signAt; rw [(swapCtx s).2]
  cases d
  · exact ⟨⟨rfl,rfl⟩,l,r⟩
  · have q := Seeker.Refine314.exchange p
    exact ⟨⟨signTurn s p.2.2.1.2.2 0,signOther s 0 1 (by decide)⟩,
      (signTurn _ q.2.2.1.2.2 0).trans (congrArg spin l),(signOther _ 0 1 (by decide)).trans r⟩

theorem sameHead (p : paid C hr x w s) (d : Bool) :
    head (first d s) = head (first d (exchangeRoom s)) := by
  obtain ⟨⟨a,b⟩,c,e⟩ := signs p d
  rw [headings,headings,a,b,c,e]
  exact (show ∀ (d : Bool) (a b : Signs), fromSigns (moved d a) b = fromSigns (moved d b) a from by decide) _ _ _

theorem sampleTest {G : Type*} [AddCommGroup G] (R : JointM →+ G)
    (double : ∀ z : G, z+z=0 → z=0) (swap : ∀ A, R A.transpose = R A) :
    (R (knockFirst sample) = R (knockFirst sample.transpose)) ↔
    ∀ A, R (knockSecond A) = R (knockFirst A) := by
  have diff : knockFirst sample - knockFirst sample.transpose = -Astra.ExchangeCancel316.diagOffer := by decide
  rw [← sub_eq_zero,← map_sub,diff,map_neg,neg_eq_zero]
  rw [Astra.ExchangeCancel316.afterExchange R double swap,Astra.ExchangeCancel316.witness.2.2]

theorem flagCriterion : ∀ (d : Bool) (a b : Signs),
    (flag (moved d a) b = flag (moved d b) a) ↔ (d && offDiagonal a b) = false := by decide

theorem count : (Finset.univ.filter (fun z : Signs × Signs => offDiagonal z.1 z.2)).card = 8 := by decide

end Astra.ExchangeMates316

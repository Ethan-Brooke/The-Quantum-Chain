/-
name: APFVoid_on_the_original_launches_the_four_later_cuts_of_the_two_exchanged_histories_have_one_paid_future_so_no_word_back_restores_the_earlier_test
title: On the original launches the four later cuts of the two exchanged histories have one paid future, so no word back restores the earlier test
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. signsAfter: following the first member twice, or then turning the other, is one further knock of the array.
 2. finalCuts: on the receiver that keeps the diagonal sign, all four later comparisons agree on every paid test, at the original whole three epsilon.
 3. noReturnedTest: no one word after them restores the earlier test on both. launched: both histories come from the original launches.
note: The comparison is of this receiver. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheCountsOfKnocksForASecondKnockOfTheSameMemberOrOfTheOther
import Theorems.Thm_APFVoid_two_histories_that_exchange_tells_apart_only_at_the_middle_meet_at_the_next_knock_so_a_way_back_for_both_forces_one_shared_turn
import Definitions.Def_APFVoid_OneFurtherKnockOfEitherMemberAndArraysTheSameUpToChangingTheTwoOver

set_option autoImplicit false

namespace Astra.StripReturn316

open APFSib.JointSheets Astra.SumKeeper316

open LawsOfForm APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Seeker.Frame194 (exchangeRoom exchangeWord swapCtx)

open Seeker.Meet317 (Local raw)

open Astra.ExchangeMates316 Astra.KnockAfterKeeper316 Astra.SumDetector316

theorem signsAfter (a b : Signs) (i : Bool) :
    rawPair (rotate (firstCount i) a) (rotate (secondCount i) b) =
      next i (knockFirst (rawPair a b)) :=
  (show ∀ a b i, rawPair (rotate (firstCount i) a) (rotate (secondCount i) b) =
    next i (knockFirst (rawPair a b)) from by decide) a b i

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

/-- On the diagonal-sign receiver all four later comparisons agree on every
    paid test, with both original guards and the original whole bill. -/
theorem finalCuts (p : paid C hr x w s) (book : booked s)
    (l : signAt s 0 = leftSign) (r : signAt s 1 = rightSign) (i j : Bool) :
    futures C x (again w i) (again (w.append exchangeWord) j) ∧
    (∀ ε, Seeker.Price086.bill86 ε (again w i) = 3*ε) ∧
      ∀ ε, Seeker.Price086.bill86 ε (again (w.append exchangeWord) j) = 3*ε := by
  obtain ⟨a,g,u,v⟩ := executed p (firstCount i) (secondCount i)
  obtain ⟨b,h,y,z⟩ := executed (Seeker.Refine314.exchange p) (firstCount j) (secondCount j)
  have bs : booked (reached s (firstCount i) (secondCount i)) := by
    unfold booked; rw [g]; exact book
  have bt : booked (reached (exchangeRoom s) (firstCount j) (secondCount j)) := by
    unfold booked; rw [h]; exact book
  have sl : signAt (exchangeRoom s) 0 = rightSign := by unfold signAt; rw [(swapCtx s).1]; exact r
  have sr : signAt (exchangeRoom s) 1 = leftSign := by unfold signAt; rw [(swapCtx s).2]; exact l
  refine ⟨(exactOneNumber a b bs bt (g.trans h.symm)).2 ?_,
    (funded a bs true).1.2.2.2.2.1,(funded b bt true).1.2.2.2.2.1⟩
  rw [raw,raw,u,v,y,z,l,r,sl,sr]
  exact (show ∀ i j, oneNumber (rawPair (rotate (firstCount i) leftSign) (rotate (secondCount i) rightSign)) =
    oneNumber (rawPair (rotate (firstCount j) rightSign) (rotate (secondCount j) leftSign)) from by decide) i j

/-- A proposed common native reverse need only reproduce one specified
    earlier positive/negative admission test. Even this is impossible here. -/
theorem noReturnedTest (p : paid C hr x w s) (book : booked s)
    (l : signAt s 0 = leftSign) (r : signAt s 1 = rightSign) (i j : Bool) :
    let ask := Astra.RawCrossed316.query (bin true)
    ¬ ∃ back : Local,
      (InClass C gTwo x ⟨gTwo,((again w i).append back).append ask⟩ ↔
        InClass C gTwo x ⟨gTwo,(watched true (before w true)).append ask⟩) ∧
      (InClass C gTwo x ⟨gTwo,((again (w.append exchangeWord) j).append back).append ask⟩ ↔
        InClass C gTwo x ⟨gTwo,(watched true (before (w.append exchangeWord) true)).append ask⟩) := by
  intro ask
  rintro ⟨back,left,right⟩
  have eq := (finalCuts p book l r i j).1 (back.append ask)
  simp only [← Word.append_assoc] at eq
  have old := (sampleAnswers p book l r).1 true
  exact Bool.noConfusion (old.1.mp (left.mp (eq.mpr (right.mpr (old.2.mpr rfl)))))

/-- Both original launches can be prepared for this very comparison. -/
theorem launched (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) :
    let x := Seeker.Source241.initial (Astra.Launch316.realInput side)
    ∃ (w : Local) (s : Room), paid C hr x w s ∧ booked s ∧
      signAt s 0 = leftSign ∧ signAt s 1 = rightSign ∧
      ∀ i j : Bool, futures C x (again w i) (again (w.append exchangeWord) j) := by
  obtain ⟨w,s,p,b,l,r,_⟩ := Astra.ExchangeMates316.original C hc hr side leftSign rightSign
  exact ⟨w,s,p,b,l,r,fun i j => (finalCuts p b l r i j).1⟩

end Astra.StripReturn316

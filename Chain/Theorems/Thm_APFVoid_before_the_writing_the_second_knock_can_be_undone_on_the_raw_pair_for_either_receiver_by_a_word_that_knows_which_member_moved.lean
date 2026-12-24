/-
name: APFVoid_before_the_writing_the_second_knock_can_be_undone_on_the_raw_pair_for_either_receiver_by_a_word_that_knows_which_member_moved
title: Before the writing, the second knock can be undone on the raw pair for either receiver, by a word that knows which member moved
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. itinerary: the three places of a sign after no knock, one and two.
 2. rawReturn: three further knocks of the member that moved, before the writing, give all the paid futures of the first cut on either receiver, at three epsilon.
note: The word depends on which member moved. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_on_the_original_launches_the_four_later_cuts_of_the_two_exchanged_histories_have_one_paid_future_so_no_word_back_restores_the_earlier_test
import Definitions.Def_APFVoid_TheCountsOfKnocksForASecondKnockOfTheSameMemberOrOfTheOther

set_option autoImplicit false

namespace Astra.StripReturn316

open LawsOfForm APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local)

open Astra.ExchangeMates316 Astra.KnockAfterKeeper316 Astra.SumDetector316 Astra.SumKeeper316

theorem itinerary :
    spin leftSign = (false,true) ∧ spin rightSign = leftSign ∧
    spin (spin leftSign) = (false,false) := by decide

/-- Undo the second turn at the raw pair, before writing. The returned data
    can still be sent to either of the two actual receivers, including the one
    that preserves the diagonal bit. Applies on any booked paid preparation. -/
theorem rawReturn {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : paid C hr x w s) (book : booked s) (i extra : Bool) :
    let v := early w (firstCount i) (secondCount i)
    let u := early v (if i then 0 else 3) (if i then 3 else 0)
    (∀ ε, Seeker.Price086.bill86 ε (watched extra u) = 3*ε) ∧
      futures C x (watched extra u) (watched extra (early w 1 0)) := by
  intro v u
  obtain ⟨a,g,al,ar⟩ := executed p (firstCount i) (secondCount i)
  obtain ⟨b,h,bl,br⟩ := executed a (if i then 0 else 3) (if i then 3 else 0)
  obtain ⟨m,k,ml,mr⟩ := executed p 1 0
  have bb : booked (reached (reached s (firstCount i) (secondCount i))
      (if i then 0 else 3) (if i then 3 else 0)) := by
    unfold booked; rw [h,g]; exact book
  have bm : booked (reached s 1 0) := by unfold booked; rw [k]; exact book
  have ports := (show ∀ (i : Bool) (a b : Signs),
    rotate (if i then 0 else 3) (rotate (firstCount i) a) = rotate 1 a ∧
    rotate (if i then 3 else 0) (rotate (secondCount i) b) = rotate 0 b from by decide)
    i (signAt s 0) (signAt s 1)
  have left := bl.trans ((congrArg _ al).trans (ports.1.trans ml.symm))
  have right := br.trans ((congrArg _ ar).trans (ports.2.trans mr.symm))
  have heads := (headings _).trans ((congrArg₂ fromSigns left right).trans (headings _).symm)
  exact ⟨(funded b bb extra).1.2.2.2.2.1,
    fun test => equalFutures b m bb bm (h.trans (g.trans k.symm)) heads extra
      (fun _ => congrArg₂ flag left right) test⟩

end Astra.StripReturn316

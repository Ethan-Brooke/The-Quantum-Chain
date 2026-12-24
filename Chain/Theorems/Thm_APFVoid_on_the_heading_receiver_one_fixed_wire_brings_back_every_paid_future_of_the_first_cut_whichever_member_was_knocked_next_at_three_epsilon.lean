/-
name: APFVoid_on_the_heading_receiver_one_fixed_wire_brings_back_every_paid_future_of_the_first_cut_whichever_member_was_knocked_next_at_three_epsilon
title: On the heading receiver one fixed wire brings back every paid future of the first cut, whichever member was knocked next, at three epsilon
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 nativeReturn: from any booked paid preparation, the same wire after either second knock has all the paid futures of the earlier delivery with headings alone, and the whole bill is three epsilon.
note: The way back is on the receiver that keeps the headings and not the diagonal sign. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_on_the_original_launches_the_four_later_cuts_of_the_two_exchanged_histories_have_one_paid_future_so_no_word_back_restores_the_earlier_test
import Definitions.Def_APFVoid_TheCountsOfKnocksForASecondKnockOfTheSameMemberOrOfTheOther

set_option autoImplicit false

namespace Astra.StripReturn316

open APFSib.JointSheets Astra.SumKeeper316

open LawsOfForm APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local wireAt runAt)

open Astra.ExchangeMates316 Astra.KnockAfterKeeper316 Astra.SumDetector316

/-- The actual common reverse on the heading receiver. Starting on any booked
    paid preparation, recover every paid future of the first cut, irrespective
    of which occupant was turned next. The inverse itself costs no extra key. -/
theorem nativeReturn {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : paid C hr x w s) (book : booked s) (i : Bool) :
    let v := early w (firstCount i) (secondCount i)
    let z := reached s (firstCount i) (secondCount i)
    let back := (watched false v).append (wireAt (wire false 3 0))
    Seeker.Persistence307.paid C hr x back (runAt (wire false 3 0) (endRoom false z)) ∧
      (∀ ε, Seeker.Price086.bill86 ε back = 3*ε) ∧
      futures C x back (watched false (early w 1 0)) := by
  intro v z back
  obtain ⟨a,g,al,ar⟩ := executed p (firstCount i) (secondCount i)
  have bz : booked z := by unfold booked; rw [show z.1 = s.1 from g]; exact book
  obtain ⟨paidBack,_,same⟩ := postpone a bz false 3 0 (by decide)
  obtain ⟨b,h,bl,br⟩ := executed a 3 0
  obtain ⟨m,k,ml,mr⟩ := executed p 1 0
  have bb : booked (reached z 3 0) := by unfold booked; rw [h,g]; exact book
  have bm : booked (reached s 1 0) := by unfold booked; rw [k]; exact book
  have heads : head (reached z 3 0) = head (reached s 1 0) := by
    rw [headings,headings,bl,br,al,ar,ml,mr]
    exact (show ∀ (a b : Signs) (i : Bool),
      fromSigns (rotate 3 (rotate (firstCount i) a)) (rotate 0 (rotate (secondCount i) b)) =
        fromSigns (rotate 1 a) (rotate 0 b) from by decide) _ _ i
  refine ⟨paidBack,paidBack.2.2.2.2.1,?_⟩
  intro k' test
  exact (same test).trans (equalFutures b m bb bm (h.trans (g.trans k.symm)) heads false (by simp) test)

end Astra.StripReturn316

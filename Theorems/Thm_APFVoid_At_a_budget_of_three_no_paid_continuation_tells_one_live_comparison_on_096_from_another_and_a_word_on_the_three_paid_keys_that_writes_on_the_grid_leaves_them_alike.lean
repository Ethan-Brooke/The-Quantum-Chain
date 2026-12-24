/-
name: APFVoid_At_a_budget_of_three_no_paid_continuation_tells_one_live_comparison_on_096_from_another_and_a_word_on_the_three_paid_keys_that_writes_on_the_grid_leaves_them_alike
title: At a budget of three no paid continuation tells one live comparison on 096 from another, and a word on the three paid keys that writes on the grid leaves them alike
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 051, can an earlier answer survive the last member of a merge on 096 (Closet void/early-096), 23 December 2026, 20:03, in the layout of its Standalone051. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 facing, grid, book, alike, collapse.
note: The word is put in once, before the last member, and is the same for all that is compared. The list of visits is made from the held experiment. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_While_a_comparison_on_096_is_live_its_room_is_told_by_how_far_its_reference_and_its_signal_reach_and_it_follows_at_a_budget_of_three_just_what_any_other_live_one_does
import Definitions.Def_APFVoid_TheRoomOfAComparisonWhileItIsLive

set_option autoImplicit false

noncomputable section

namespace Astra.Budget051

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open Lone096 (Tap Tape add play done val cell)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open JointReading096 (finalRoom)

open LineWire096 (finish)

open LiveRounds096 (three four)

open Local046 (suffix)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal firstLap secondLap)

open TwoWaysGrid (JField tickFirst tickSecond)

open Reopen096 (Live)

open SingleReturn096 (single)

open Sweep096 (back)

open NativeGuard096 (data)

open Flight047 (R S)

open Erase047 (writes)

open Seeker.Cells151 (residual)

open Live051 (mid test)

open TwoRouteCounts096 (field)

theorem facing (p : Tape) : (mid p).1=(TwoRouteCounts096.room (R p) (S p)).1 := by
  unfold mid
  rw [LapTests096.coordinates]
  rfl

theorem grid (p : Tape) : (mid p).1.2=field (R p) (S p) := congrArg Prod.snd (facing p)

theorem book (p q : Tape) : (mid p).1.1=(mid q).1.1 := by rw [facing,facing];rfl

theorem alike (p q : Tape) : point 1 (play p)=point 1 (play q) := by
  apply (Divide047.paid _ _ _).mpr
  intro g u
  rw [test p 1 three.ge,test q 1 three.ge]
  apply and_congr_left
  intro fee
  have pay : charge u ⊆ keys := by
    have h : (keys ∪ charge u).card≤3 := by
      change ((↑(keys ∪ charge u).card:NNReal)) ≤ _ at fee
      rw [three] at fee
      exact_mod_cast fee
    have k := TwoRouteCounts096.prefixCost []
    rw [(TwoRouteCounts096.supplied []).2] at k
    exact Finset.union_eq_left.mp (Finset.eq_of_subset_of_card_le
      Finset.subset_union_left (h.trans k.ge)).symm
  have a := LapTests096.even (p.map cell)
  have b := LapTests096.even (q.map cell)
  exact LapTests096.response _ _ _ _ _ _ (grid p) (grid q) (book p q) rfl
    (a.1.trans b.1.symm) (a.2.trans b.2.symm) u pay

theorem collapse (p q : Tape) (w : W) (pay : charge w ⊆ keys) (k : writes w) (C : NNReal) :
    point C ((play p).append w)=point C ((play q).append w) := by
  apply (Divide047.paid _ _ _).mpr
  intro g u
  rw [Word.append_assoc,Word.append_assoc]
  rcases lt_or_ge (cap C gTwo) 3 with lo|lo
  · exact iff_of_false (Live051.low p C lo _) (Live051.low q C lo _)
  rw [test p C lo,test q C lo]
  apply and_congr_left
  intro _
  have a := LapTests096.even (p.map cell)
  have b := LapTests096.even (q.map cell)
  exact Erase047.collapse _ _ _ _ _ _ (grid p) (grid q) (book p q) rfl
    (a.1.trans b.1.symm) (a.2.trans b.2.symm) w u pay k

end Astra.Budget051

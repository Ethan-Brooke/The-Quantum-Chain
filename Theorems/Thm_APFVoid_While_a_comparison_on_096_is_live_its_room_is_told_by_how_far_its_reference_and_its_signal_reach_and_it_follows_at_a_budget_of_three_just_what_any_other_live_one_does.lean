/-
name: APFVoid_While_a_comparison_on_096_is_live_its_room_is_told_by_how_far_its_reference_and_its_signal_reach_and_it_follows_at_a_budget_of_three_just_what_any_other_live_one_does
title: While a comparison on 096 is live its room is told by how far its reference and its signal reach, and it follows at a budget of three just what any other live one does
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 051, can an earlier answer survive the last member of a merge on 096 (Closet void/early-096), 23 December 2026, 20:03, in the layout of its Standalone051. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 track, paid, test, low, before.
note: The word is put in once, before the last member, and is the same for all that is compared. The list of visits is made from the held experiment. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheRoomOfAComparisonWhileItIsLive
import Theorems.Thm_APFVoid_After_shortening_two_families_agree_on_every_paid_continuation_of_each_first_comparison_and_each_later_permitted_one_exactly_when_the_oriented_counts_agree_at_each_output
import Definitions.Def_APFVoid_TheHistoryOfTestedEndsAndAllTheComparisonsOnTheShortenedHistories

set_option autoImplicit false

noncomputable section

namespace Astra.Live051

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

theorem track (p : Tape) :
    ∃ s, Live (play p) s (back single single) (p.map cell) ∧ data s=data home := by
  induction p with
  | nil => exact ⟨_,Classical.choose_spec Lone096.start,rfl⟩
  | cons i p ih =>
    obtain ⟨x,h,k⟩ := ih
    obtain ⟨y,e,g⟩ := Lone096.stepAt h i
    exact ⟨y,e,g.trans k⟩

theorem paid (p : Tape) : charge (play p)=keys := by
  obtain ⟨s,h,_⟩ := track p
  exact h.2.1

theorem test (p : Tape) (C : NNReal) (lo : 3≤cap C gTwo) {g : Ctx}
    (u : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,(play p).append u⟩ ↔
      (∃ z, Executes step u (mid p) z) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  obtain ⟨s,h,k⟩ := track p
  have h0 : Live Lone096.beginWord home (back single single) [] := Classical.choose_spec Lone096.start
  have e : residual C s=residual C (mid p) := by
    apply (Seeker.Cells151.sameGrid C s (mid p) h.2.2.1 (Written096.three.le.trans lo)).mpr
    exact ⟨fun i => (h.2.2.2.1 i).trans (h0.2.2.2.1 i).symm,fun j => congrFun k j⟩
  rw [Written096.suffix h.1 h.2.1,e]
  rfl

theorem low (p : Tape) (C : NNReal) (lo : cap C gTwo<3) {g : Ctx} (u : Word Fr gTwo g) :
    ¬InClass C gTwo source ⟨g,(play p).append u⟩ := by
  intro h
  have e : calibration gTwo (charge ((play p).append u)) ≤ cap C gTwo := h.2
  rw [charge_append,paid] at e
  have k : calibration gTwo keys ≤ calibration gTwo (keys ∪ charge u) := by
    change ((keys.card:ℕ):NNReal) ≤ ((↑(keys ∪ charge u).card : NNReal))
    exact_mod_cast Finset.card_le_card (Finset.subset_union_left : keys ⊆ keys ∪ charge u)
  exact lo.not_ge (Written096.three.ge.trans (k.trans e))

theorem before (p q : Tape) :
    (∀ C, point C (play p)=point C (play q)) ↔ atEnd p=atEnd q := by
  constructor
  · exact fun h => Keep047.carry _ _ (h 2) finish
  · intro h C
    have grid : finalRoom (p.map cell)=finalRoom (q.map cell) := by
      rw [JointReading096.erased 2 four.ge,List.length_map,List.length_map]
      exact (equal _ _).mp h
    apply (Divide047.paid _ _ _).mpr
    intro g u
    rcases lt_or_ge (cap C gTwo) 3 with lo|lo
    · exact iff_of_false (low p C lo u) (low q C lo u)
    · rw [test p C lo,test q C lo,mid,mid,grid]

end Astra.Live051

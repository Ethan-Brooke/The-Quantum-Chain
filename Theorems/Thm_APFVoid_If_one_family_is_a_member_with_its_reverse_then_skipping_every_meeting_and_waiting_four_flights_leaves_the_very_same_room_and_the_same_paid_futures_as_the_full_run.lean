/-
name: APFVoid_If_one_family_is_a_member_with_its_reverse_then_skipping_every_meeting_and_waiting_four_flights_leaves_the_very_same_room_and_the_same_paid_futures_as_the_full_run
title: If one family is a member with its reverse then skipping every meeting and waiting four flights leaves the very same room and the same paid futures as the full run
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 041, what a single occupants re-entry decides on 096 (Closet void/reentry-096), 23 December 2026, 15:25. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 same, coasts, empty, sameZero, unseen, detected: exactly when the full answer is nought.
note: So cancelling alone does not show that the members met. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AWordThatHasSpentItsKeysAndStandsAtAListOfFlightsAndFourNeutralFlights
import Theorems.Thm_APFVoid_A_wire_that_turns_every_place_of_the_line_by_one_knock_at_once_leaves_all_four_meetings_still_to_come_after_any_number_of_turns_and_the_room_can_be_cleared_at_three_units
import Definitions.Def_APFVoid_AWireThatTurnsEveryPlaceOfTheLineAtOnce

set_option autoImplicit false

noncomputable section

namespace Astra.SameStop096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open JointReading096 (Family grid finalRoom measured unit)

open JointFlight096 (Slot leg route code)

open TwoInputs096 (Phase)

open CommonLine096 (played atCut)

theorem same {w v : W} {l r : List Slot} (h : Ends w l) (k : Ends v r)
    (e : finalRoom l=finalRoom r) (C : NNReal) {g : Ctx} (tail : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,w.append tail⟩ ↔ InClass C gTwo source ⟨g,v.append tail⟩ := by
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ (_ ∧ ((charge _).card:NNReal) ≤ _)
  rw [charge_append,charge_append,h.2,k.2]
  apply and_congr_left
  intro _
  have cut (u : W) (a : Executes step u source (finalRoom r)) :
      (∃ y, Executes step (u.append tail) source y) ↔ ∃ y, Executes step tail (finalRoom r) y := by
    constructor
    · rintro ⟨y,m⟩
      obtain ⟨_,pre,rest⟩ := (executes_append step _ _ _ _).mp m
      rw [(Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ a)] at rest
      exact ⟨_,rest⟩
    · rintro ⟨y,m⟩
      exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,a,m⟩⟩
  rw [cut w (e ▸ h.1),cut v k.1]

theorem coasts {w : W} {l : List Slot} (h : Ends w l) (n : ℕ) :
    Ends (coast w n) (List.replicate n none ++ l) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have k := JointFlight096.delivered none ((List.replicate n none ++ l).map code)
    rw [coast,List.replicate_succ,List.cons_append]
    exact ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,k.1⟩,
      by rw [charge_append,ih.2,Finset.union_eq_left.mpr k.2]⟩

theorem empty (a b : Family) (n : ℕ) : Ends (silent a b n) (grid 2 2 [] []) := by
  have r := CommonLine096.bypass a b n 0
  exact coasts (l:=[]) ⟨r.1,r.2.1⟩ 4

theorem sameZero {a b : Family} (n : ℕ) (ha : a.length≤2) (hb : b.length≤2)
    (C : NNReal) (ok : 4≤cap C gTwo) :
    (∀ {g : Ctx} (v : Word Fr gTwo g),
      InClass C gTwo source ⟨g,(silent a b n).append v⟩ ↔ Once096.offer a b C v) ↔
      Once096.reading a b C=0 := by
  have h (l : List Slot) : Ends (route l) l := JointFlight096.whole _
  have eq {g : Ctx} (v : Word Fr gTwo g) :
      InClass C gTwo source ⟨g,(silent a b n).append v⟩ ↔ Once096.offer [] [] C v :=
    (same (empty a b n) (h _) rfl C v).trans
      ((Once096.sameUse _ _ _ _).trans (Complete096.every [] [] (by simp) (by simp) _ _)).symm
  have z : Once096.reading [] [] C=0 := by
    rw [Once096.measured [] [] (by simp) (by simp),JointReading096.pairs C ok]; rfl
  rw [← z,← ContactTests096.profile C ok a b [] [] ha hb (by simp) (by simp)]
  exact forall_congr' fun g => forall_congr' fun v => by rw [eq v]; exact iff_comm

theorem unseen (x : Phase) (b : Family) (n : ℕ) (hb : b.length≤2)
    (C : NNReal) (ok : 4≤cap C gTwo) :
    Ends (silent [x,x+2] b n) (grid 2 2 [x,x+2] b) ∧
    Ends (silent b [x,x+2] n) (grid 2 2 b [x,x+2]) ∧
    ∀ {g : Ctx} (v : Word Fr gTwo g),
      (InClass C gTwo source ⟨g,(silent [x,x+2] b n).append v⟩ ↔ Once096.offer [x,x+2] b C v) ∧
      (InClass C gTwo source ⟨g,(silent b [x,x+2] n).append v⟩ ↔ Once096.offer b [x,x+2] C v) := by
  have d := ContactTests096.cancel C ok x b hb
  have fits : [x,x+2].length≤2 := by simp
  have a := empty [x,x+2] b n
  have c := empty b [x,x+2] n
  exact ⟨⟨by rw [d.2.2.1]; exact a.1,a.2⟩,⟨by rw [d.2.2.2.1]; exact c.1,c.2⟩,
    fun v => ⟨(sameZero n fits hb C ok).mpr d.1 v,(sameZero n hb fits C ok).mpr d.2.1 v⟩⟩

theorem detected (n : ℕ) (C : NNReal) (ok : 4≤cap C gTwo) :
    ¬∀ {g : Ctx} (v : Word Fr gTwo g),
      InClass C gTwo source ⟨g,(silent [0,0] [0,0] n).append v⟩ ↔ Once096.offer [0,0] [0,0] C v := by
  intro h
  have z := (sameZero (a:=[0,0]) (b:=[0,0]) n (by simp) (by simp) C ok).mp h
  rw [ContactTests096.fourLikes C ok,TwoInputs096.calibration.1] at z
  contradiction

end Astra.SameStop096

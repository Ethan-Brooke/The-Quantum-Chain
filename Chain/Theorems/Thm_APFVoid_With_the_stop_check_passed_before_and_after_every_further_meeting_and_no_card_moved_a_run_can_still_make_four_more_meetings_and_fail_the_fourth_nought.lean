/-
name: APFVoid_With_the_stop_check_passed_before_and_after_every_further_meeting_and_no_card_moved_a_run_can_still_make_four_more_meetings_and_fail_the_fourth_nought
title: With the stop check passed before and after every further meeting and no card moved, a run can still make four more meetings and fail the fourth nought
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 045, the fourth nought and a single turned pair on 096 (Closet void/fourth-096), 23 December 2026, 17:14. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 mirror, sameContact, keep, held, accepted, fullTask, value, failsEvenChecked: the later futures at three records are the same.
note: P10 is not claimed derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FurtherMeetingsMadeAtThePassedStopWithTheCheckPutBeforeAndAfterEach
import Theorems.Thm_APFVoid_Every_full_directed_run_of_one_round_gives_the_fourth_nought_when_the_later_test_is_put_before_clearing_and_a_run_opened_again_for_further_rounds_does_not
import Definitions.Def_APFVoid_ARunOpenedAgainForANumberOfRoundsAndTheLaterTest

set_option autoImplicit false

noncomputable section

namespace Astra.AtStop096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open Sweep096 (back)

open Reopen096 (Live checked askStop)

open Selected096 (contact)

open JointFlight096 (code)

open NativeGuard096 (data)

open ReturnPass096 (upto)

open LevelTrial096 (load)

private theorem mirror (p q : Line096.Seat) :
    code (JointReading096.encounter p q) = code (JointReading096.encounter q p) := by
  cases p with
  | none => cases q <;> rfl
  | some u => cases q with
    | none => rfl
    | some v => fin_cases u <;> fin_cases v <;> decide +kernel

theorem sameContact (x y : Family) (i : Site) :
    code (contact (exchanged i) (back x y))=code (contact i (input x y)) := by
  rcases i with ⟨j,k⟩
  cases j <;> cases k
  · exact mirror y[0]? x[0]?
  · exact mirror y[1]? x[0]?
  · exact mirror y[0]? x[1]?
  · exact mirror y[1]? x[1]?

theorem keep {w s x y l} (h : Live w s (back x y) l) (i : Site) :
    ∃ z, Live (w.append (again x y i)) z (back x y) (contact i (input x y)::l) ∧
      data z=data s := by
  let j := exchanged i
  let b := arm (contact j (back x y))
  have e : finalRoom (contact j (back x y)::l)=finalRoom (contact i (input x y)::l) := by
    rw [finalRoom,finalRoom,List.map_cons,List.map_cons,sameContact]
  have r := Selected096.stepAt h.2.2 j
  have grid := r.1.trans (congrArg Prod.fst e)
  have go : Executes step (again x y i) s (Selected096.result s j b) :=
    (Selected096.move _ _ _ _).mpr ⟨by rw [h.2.2.2.2],rfl⟩
  refine ⟨_,Reopen096.next h go (Selected096.spent _ _) ⟨grid,r.2⟩,?_⟩
  have k := NativeGuard096.writes (Selected096.guard j b) id s
  have f := Selected096.fly (Line096.waitFor b) _ _ k.2
  unfold data Selected096.result
  rw [f.2]
  exact k.1

theorem held {w s x y l} (h : Live w s (back x y) l) (t : Trace) :
    ∃ z, Live (watch w x y t) z (back x y) (slots t x y ++ l) ∧ data z=data s := by
  induction t with
  | nil => exact ⟨_,checked h⟩
  | cons i t ih =>
    obtain ⟨_,k,d⟩ := ih
    obtain ⟨_,r,m⟩ := keep k i
    exact ⟨_,(checked r).1,(checked r).2.trans (m.trans d)⟩

theorem accepted {x y p e} (plan : Pass (input x y) p e) (t : Trace) :
    ∃ z, Live (base x y p t) z (back x y) (slots (t++block) x y) ∧
      InClass 1 gTwo source ⟨gTwo,(base x y p t).append askStop⟩ ∧
      Ends (endAt x y p t) (slots (t++block) x y) := by
  obtain ⟨_,k⟩ := ReturnPass096.live plan 0
  obtain ⟨z,r,_⟩ := held k t
  rw [show slots (t++block) x y=slots t x y ++ slots (visits 1) x y by
    rw [slots,List.map_append]; rfl]
  exact ⟨z,r,(Reopen096.current r).mpr rfl,Reopen096.close r⟩

theorem fullTask {x y p e} (plan : Pass (input x y) p e) (t : Trace) :
    Seeker.Persistence307.paid 1 Reopen096.hr source (endAt x y p t)
      (finalRoom (slots (t++block) x y)) := by
  obtain ⟨_,_,_,k⟩ := accepted plan t
  exact ReturnPass096.registered k

theorem value {x y p e} (plan : Pass (input x y) p e) (t : Trace) :
    ReturnPass096.blank (endAt x y p t) ↔ OpenContact096.cancels (t++block) x y := by
  obtain ⟨_,_,_,k⟩ := accepted plan t
  have eq : LevelTrial096.portsOf (endAt x y p t)=OpenContact096.ports (t++block) x y :=
    (LevelTrial096.bindAt k).trans (LevelTrial096.bindAt (Diagonal096.completes _ _ _)).symm
  rw [ReturnPass096.blank,eq,LevelTrial096.equalsZero]

theorem failsEvenChecked {p e} (plan : Pass (input load load) p e) :
    ReturnPass096.blank (endAt load load p [a,a]) ∧
    ¬ReturnPass096.blank (endAt load load p ([a,a]++block)) ∧
    Spent096.same 1 (endAt load load p [a,a]) (endAt load load p ([a,a]++block)) := by
  obtain ⟨_,_,_,h⟩ := accepted plan [a,a]
  obtain ⟨_,_,_,k⟩ := accepted plan ([a,a]++block)
  rw [value plan,value plan]
  refine ⟨?_,?_,(Spent096.terminal h k 1 three.ge).mpr (.inl (by rw [three]; norm_num))⟩
  · change VoidCounts096.skew a (List.replicate (2*1) a ++ visits 1)=0
    rw [RoundVoid096.challenge]; decide
  · change VoidCounts096.skew a (List.replicate (2*1) a ++ visits 2)≠0
    rw [RoundVoid096.challenge]; decide

end Astra.AtStop096

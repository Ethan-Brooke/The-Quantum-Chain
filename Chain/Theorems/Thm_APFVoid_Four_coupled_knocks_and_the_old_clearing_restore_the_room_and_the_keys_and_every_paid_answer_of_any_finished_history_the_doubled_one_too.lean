/-
name: APFVoid_Four_coupled_knocks_and_the_old_clearing_restore_the_room_and_the_keys_and_every_paid_answer_of_any_finished_history_the_doubled_one_too
title: Four coupled knocks and the old clearing restore the room and the keys and every paid answer of any finished history, the doubled one too
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 048, the returns already on 096 (Closet void/return-096), 23 December 2026, 18:51. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 steps, add, field, cycle, reverse, tells, separates, test, exactly, both.
note: None of the four is claimed to be a hold by itself. P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ANumberOfCoupledKnocksAndTheRestOfTheRoundWithTheOldClearing
import Theorems.Thm_APFVoid_With_a_word_of_its_own_a_history_of_several_rounds_is_brought_to_one_visit_after_some_vacant_visits_exactly_when_the_rounds_are_at_most_one_more_than_twice_those
import Theorems.Thm_APFVoid_Under_the_original_double_knock_with_its_field_turn_the_usual_sign_changes_and_the_mirror_stays_and_after_four_the_field_is_back_and_all_can_be_cleared_with_no_meeting
import Definitions.Def_APFVoid_AHistoryWithVacantVisitsAddedAndAWordThatBringsOneHistoryToAnotherSoDelayed
import Definitions.Def_APFVoid_TheOriginalDoubleKnockWithItsFieldTurnAndRunsOfIt

set_option autoImplicit false

noncomputable section

namespace Astra.Orbit048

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

open Lone096 (Tap Tape cell done val)

open Lone096.Tap

open Balance046 (same exactSame together stretch value rev opposite)

open ReturnPass096 (blank)

open Lone096 (play)

open Local046 (suffix)

open APFB01 (physicalClass PhysicalState)

open Divide047 (point atEnd equal)

open Balance046 (form shown bound)

open Reach047 (can cone back along inverse reflect width)

open APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open TwoWaysGrid (JField zeroJ)

open RouteRim096 (Rim level contrast diagonal)

open Flight047 (R S onward height)

open TwoRouteCounts096 (room probe field)

open RoundVoid096 (reversals check)

open SingleReturn096 (single)

open Order047 (free iffOnward)

open Flight047 (flight coordinates)

open Result047 (target base)

open Keep047 (moved)

open Reuse047 (varies)

open OriginalBoth096 (body fieldBack)

open Seeker.Past245 (coupled spinCost)

open HeldRoute096 (clean cleanRun)

theorem steps (s : Room) (n : ℕ) :
    Executes step (turns n) s (body^[n] s) ∧ charge (turns n) ⊆ keys ∧
    (body^[n] s).1=(s.1.1,turnField^[n] s.1.2) := by
  induction n with
  | zero => exact ⟨rfl,Finset.empty_subset _,rfl⟩
  | succ n ih =>
    rw [turns,Function.iterate_succ_apply',charge_append]
    have v := ih.2.2
    refine ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,_,⟨trivial,rfl⟩,rfl⟩,
      Finset.union_subset ih.2.1 spinCost,?_⟩
    change ((body^[n] s).1.1,turnField (body^[n] s).1.2)=_
    rw [v,Function.iterate_succ_apply']

theorem add (i j : ℕ) : turns (i+j)=(turns i).append (turns j) := by
  induction j with
  | zero => simp [turns,Word.append_nil]
  | succ j ih => rw [←Nat.add_assoc,turns,ih,turns,Word.append_assoc]

theorem field (n : ℕ) (f : JField) : turnField^[4*n] f=f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Function.iterate_add_apply,fieldBack,ih]

theorem cycle {l : List Slot} {w : W} (k : Ends w l) (n : ℕ) :
    Ends ((w.append (turns (4*n))).append clean) l := by
  have h := steps (finalRoom l) (4*n)
  have b := cleanRun (body^[4*n] (finalRoom l))
  have e : ((body^[4*n] (finalRoom l)).1,EmissionMultiplicity.kept.2)=finalRoom l := by
    apply Prod.ext
    · change (body^[4*n] (finalRoom l)).1=(finalRoom l).1
      rw [h.2.2,field]
    · exact (ContactRun096.booked _).symm
  rw [e] at b
  refine ⟨(executes_append step _ _ _ _).mpr
    ⟨_,(executes_append step _ _ _ _).mpr ⟨_,k.1,h.1⟩,b⟩,?_⟩
  rw [charge_append,charge_append,k.2,Finset.union_eq_left.mpr h.2.1,
    Finset.union_eq_left.mpr Banks096.cleanFee]

theorem reverse {l : List Slot} {w : W} (k : Ends w l) (n : ℕ) (C : NNReal) :
    point C ((w.append (turns n)).append (finishTurn n))=point C w := by
  have u := cycle k n
  rw [show 4*n=n+3*n by omega,add,←Word.append_assoc] at u
  rw [finishTurn,←Word.append_assoc]
  exact (Divide047.paid _ _ _).mpr (fun z => SameStop096.same u k rfl C z)

theorem tells (w v : W) (h : ∀ p, point 2 (((done p).append w).append v)=atEnd p) :
    varies w := by
  refine ⟨[],[up],?_⟩
  intro k
  have e := Keep047.carry _ _ k v
  rw [h,h,equal] at e
  cases e.1

theorem separates (n : ℕ) : varies (turns n) :=
  tells _ (finishTurn n) (fun p => reverse (Lone096.endAt p) n 2)

theorem test {t : Trace} (h : reversals t) (ne : 0<t.length) :
    (∃ n : ℕ, 0<n ∧ point 2 ((finished t single single).append (turns n))=atEnd (base t))
    → check t := by
  rintro ⟨n,_,eq⟩
  have a := steps (finalRoom (slots t single single)) n
  have y : Reuse047.backPaid t := ⟨_,_,a.1,a.2.1,eq,separates n⟩
  exact ((RoundVoid096.exactly t).mpr ((Reuse047.test h ne).mp y)).2

theorem exactly {t : Trace} (h : reversals t) (ne : 0<t.length) :
    point 2 (((finished t single single).append (turns 1)).append (finishTurn 1))=atEnd (base t)
      ↔ check t := by
  rw [reverse (Diagonal096.completes t single single),←Result047.reading,eq_comm,
    (Result047.nontrivial h ne).2,←RoundVoid096.exactly,and_iff_right h]

theorem both : (∀ p, point 2 (((done p).append (turns 1)).append (finishTurn 1))=atEnd p) ∧
    ¬check (visits 2) ∧
    ¬∃ n : ℕ, 0<n ∧ point 2 ((finished (visits 2) single single).append (turns n))=atEnd (base (visits 2)) :=
  ⟨fun p => reverse (Lone096.endAt p) 1 2,Separation046.actual.2.2,
    fun e => Separation046.actual.2.2 (test Separation046.actual.2.1 (by rw [LiveRounds096.number];decide) e)⟩

end Astra.Orbit048

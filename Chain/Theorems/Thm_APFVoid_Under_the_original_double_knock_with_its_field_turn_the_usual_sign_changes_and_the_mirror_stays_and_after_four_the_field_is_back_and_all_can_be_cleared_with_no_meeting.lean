/-
name: APFVoid_Under_the_original_double_knock_with_its_field_turn_the_usual_sign_changes_and_the_mirror_stays_and_after_four_the_field_is_back_and_all_can_be_cleared_with_no_meeting
title: Under the original double knock with its field turn the usual sign changes and the mirror stays, and after four the field is back and all can be cleared with no meeting
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 041, what a single occupants re-entry decides on 096 (Closet void/reentry-096), 23 December 2026, 15:25. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 bodyMem, liftHeld, moves, original, actualRead, comparison, skipped, fieldBack, back, fullPeriod: the step of Seeker 245, as it is.
note: One step of a proof is lighter, for the memory limit. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheOriginalDoubleKnockWithItsFieldTurnAndRunsOfIt
import Theorems.Thm_APFVoid_On_two_held_banks_the_usual_sign_changes_at_every_common_knock_and_the_mirror_never_does_and_a_sign_that_must_change_at_each_is_one_that_either_single_knock_changes_alike
import Theorems.Thm_APFVoid_If_one_family_is_a_member_with_its_reverse_then_skipping_every_meeting_and_waiting_four_flights_leaves_the_very_same_room_and_the_same_paid_futures_as_the_full_run
import Definitions.Def_APFVoid_AQuestionOfTheTwoPhasesAskedAtTheEndAndTheMirrorSign
import Definitions.Def_APFVoid_AWordThatHasSpentItsKeysAndStandsAtAListOfFlightsAndFourNeutralFlights

set_option autoImplicit false

noncomputable section

namespace Astra.OriginalBoth096

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWaysGrid (JField)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Knock132 (after)

open Seeker.Prepare150 (atPhase advance)

open Seeker.Past245 (coupled spinCost)

open TwoInputs096 (Phase Pair lamp)

open EmissionMultiplicity (W source kept)

open JointReading096 (finalRoom)

open Banks096 (onBoth held)

open ReadTurn096 (mirror askFor)

theorem bodyMem (s : Room) : (body s).2 = (after 0 (after 1 s)).2 := by rfl

theorem liftHeld (s t : Room) (p : Pair) (h : held s p) (e : t.2 = s.2) : held t p := by
  unfold held at *
  unfold atPhase at *
  rw [e]
  exact h

theorem moves (s : Room) (p : Pair) (h : held s p) :
    Executes step coupled s (body s) ∧ held (body s) (onBoth p) ∧
    (body s).1.1=s.1.1 ∧ (body s).1.2=turnField s.1.2 := by
  have a : atPhase 0 (after 1 s) p.1 := (Seeker.Frame194.keepOther _ 0 1 (by decide)).trans h.1
  have b := advance 1 s p.2 h.2
  have c : atPhase 1 (after 0 (after 1 s)) (p.2+1) :=
    (Seeker.Frame194.keepOther _ 1 0 (by decide)).trans b
  have k : held (after 0 (after 1 s)) (onBoth p) := ⟨advance 0 _ _ a,c⟩
  refine ⟨?_,liftHeld _ _ _ k (bodyMem s),rfl,rfl⟩
  exact ⟨_,⟨trivial,rfl⟩,rfl⟩

theorem original (p : Pair) (n : ℕ) :
    Executes step (history p n) source (spun p n) ∧ charge (history p n)=keys ∧
    (spun p n).1=(surface n).1 ∧ held (spun p n) (onBoth^[n] p) := by
  induction n with
  | zero =>
    have t := Banks096.turns p 0
    refine ⟨t.1,t.2.1,t.2.2.1.trans ?_,t.2.2.2⟩
    exact (Prod.mk.eta).symm
  | succ n ih =>
    have h := moves _ _ ih.2.2.2
    have u : spun p (n+1)=body (spun p n) := Function.iterate_succ_apply' _ _ _
    rw [u,Function.iterate_succ_apply',history,charge_append,ih.2.1,Finset.union_eq_left.mpr spinCost]
    refine ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,h.1⟩,rfl,?_,h.2.1⟩
    apply Prod.ext
    · have fst := congrArg Prod.fst ih.2.2.1
      exact h.2.2.1.trans fst
    · change turnField (spun p n).1.2=turnField^[n+1] (finalRoom []).1.2
      rw [Function.iterate_succ_apply']
      exact congrArg turnField (congrArg Prod.snd ih.2.2.1)

theorem actualRead (p : Pair) (n : ℕ) (f : Pair → Bool) (b : Bool) (C : NNReal) :
    InClass C gTwo source ⟨gTwo,(history p n).append (askFor f b)⟩ ↔
      f (onBoth^[n] p)=b ∧ 3≤cap C gTwo := by
  have a := original p n
  have eq := ReadTurn096.fromHeld _ _ a.2.2.2
  have cost : charge ((history p n).append (askFor f b))=keys := by
    rw [askFor,charge_append,a.2.1,Finset.union_eq_left.mpr (NativeGuard096.fee _ _)]
  rw [Banks096.price cost]
  apply and_congr_left; intro _
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨s,past,k⟩ := (executes_append step _ _ _ _).mp h
    rw [(Seeker.Pair083.reached83 _ past).symm.trans (Seeker.Pair083.reached83 _ a.1)] at k
    have r : (f (ReadTurn096.read (spun p n))==b)=true := ((NativeGuard096.law _ _ _ _).mp k).1
    rwa [eq,beq_iff_eq] at r
  · intro h
    refine ⟨_,(executes_append step _ _ _ _).mpr ⟨_,a.1,(NativeGuard096.law _ _ _ _).mpr ⟨?_,rfl⟩⟩⟩
    change (f (ReadTurn096.read (spun p n))==b)=true
    rw [eq,h,beq_self_eq_true]

theorem comparison (p : Pair) (n : ℕ) (C : NNReal) (ok : 3≤cap C gTwo) :
    let q := onBoth^[n] p
    InClass C gTwo source ⟨gTwo,(history p (n+1)).append (askFor lamp (!lamp q))⟩ ∧
    InClass C gTwo source ⟨gTwo,(history p (n+1)).append (askFor mirror (mirror q))⟩ ∧
    ¬InClass C gTwo source ⟨gTwo,(history p (n+1)).append (askFor mirror (!mirror q))⟩ := by
  intro q
  have h := ReadTurn096.responses q.1 q.2
  rw [actualRead,actualRead,actualRead,Function.iterate_succ_apply']
  refine ⟨⟨h.1,ok⟩,⟨h.2.1,ok⟩,?_⟩
  intro k
  have neq : mirror q=(!mirror q) := h.2.1.symm.trans k.1
  cases e : mirror q <;> rw [e] at neq <;> contradiction

theorem skipped (p : Pair) (n : ℕ) (C : NNReal) :
    Executes step (bypass p n) source (surface n) ∧ charge (bypass p n)=keys ∧
    (InClass C gTwo source ⟨gTwo,bypass p n⟩ ↔ 3≤cap C gTwo) := by
  have h := original p n
  have z : ((spun p n).1,kept.2) = surface n := Prod.ext h.2.2.1 rfl
  have cl := HeldRoute096.cleanRun (spun p n)
  rw [z] at cl
  have r : Executes step (bypass p n) source (surface n) :=
    (executes_append step _ _ _ _).mpr ⟨_,h.1,cl⟩
  have fee : charge (bypass p n)=keys := by
    rw [bypass,charge_append,h.2.1,Finset.union_eq_left.mpr Banks096.cleanFee]
  exact ⟨r,fee,(Banks096.price fee C).trans (and_iff_right ⟨_,r⟩)⟩

theorem fieldBack (F : JField) : turnField^[4] F=F := by
  funext p q
  change turnJ (turnJ (turnJ (turnJ (F p q))))=F p q
  apply Prod.ext <;> apply Num4.ext <;> simp [turnJ,turn_eq]

theorem back : surface 4=finalRoom [] := by
  unfold surface
  rw [fieldBack]
  exact Prod.ext rfl (ContactRun096.booked _).symm

theorem fullPeriod (p : Pair) :
    SameStop096.Ends (bypass p 4) [] ∧
    SameStop096.Ends (SameStop096.coast (bypass p 4) 4) (JointReading096.grid 2 2 [] []) := by
  have h := skipped p 4 0
  have r : SameStop096.Ends (bypass p 4) [] := ⟨by rw [← back]; exact h.1,h.2.1⟩
  exact ⟨r,SameStop096.coasts r 4⟩

end Astra.OriginalBoth096

/-
name: APFVoid_After_two_more_laps_of_the_signal_a_further_four_of_the_reference_and_two_of_the_signal_give_the_very_room_that_one_vacant_visit_more_would_have_given
title: After two more laps of the signal a further four of the reference and two of the signal give the very room that one vacant visit more would have given
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 048, the returns already on 096 (Closet void/return-096), 23 December 2026, 18:51. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 vacancy, next, wait, home, common, distinct, different, paid.
note: P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheLapsOfOneVacantVisitAndTheLapsThatAnswerTheTwoMoreOfTheSignal
import Theorems.Thm_APFVoid_Two_more_laps_of_the_signal_keep_every_distinction_of_the_finished_histories_and_take_one_round_to_two_yet_no_word_on_the_three_paid_keys_takes_both_outcomes_back
import Definitions.Def_APFVoid_AFinishedHistoryWithTwoMoreLapsOfTheSignalAndTheHistoryOfVacantVisitsOnly

set_option autoImplicit false

noncomputable section

namespace Astra.Moving048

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

theorem vacancy (p : Tape) : (rest::p).length=p.length+1 ∧ val (rest::p)=val p := by
  refine ⟨rfl,?_⟩
  rw [Balance046.head,show unit (cell rest)=0 by rfl,zero_add]

theorem next (p : Tape) : R (rest::p)=R p+4 ∧ S (rest::p)=S p+4 := by
  have x := coordinates p
  have y := coordinates (rest::p)
  have e := vacancy p
  unfold height at x y
  omega

theorem wait (p : Tape) : Ends ((done p).append waitOne) ((rest::p).map cell) := by
  rw [waitOne,Flight047.passage]
  exact ⟨(next p).1.symm,(next p).2.symm⟩

theorem home (p : Tape) : Ends ((moved p).append answerBack) ((rest::p).map cell) := by
  have f := Flight047.run (R p) (S p+2) 4 2
  have x := Keep047.actual p
  have q : R p+4=R (rest::p) := (next p).1.symm
  have r : S p+2+2=S (rest::p) := by have := (next p).2;omega
  rw [q,r] at f
  refine ⟨?_,by rw [charge_append,x.2,answerBack,f.2,Finset.union_empty]⟩
  rw [LapTests096.coordinates]
  exact (executes_append step _ _ _ _).mpr ⟨_,x.1,f.1⟩

theorem common (p : Tape) (C : NNReal) :
    charge answerBack=∅ ∧ charge waitOne=∅ ∧
    point C ((moved p).append answerBack)=point C ((done p).append waitOne) ∧
    point C ((moved p).append answerBack)=point C (done (rest::p)) := by
  refine ⟨(Flight047.run 0 0 4 2).2,(Flight047.run 0 0 4 4).2,?_,?_⟩
  · exact (Divide047.paid _ _ _).mpr (fun z => SameStop096.same (home p) (wait p) rfl C z)
  · exact (Divide047.paid _ _ _).mpr (fun z => SameStop096.same (home p) (Lone096.endAt _) rfl C z)

theorem distinct (p q : Tape) :
    point 2 ((moved p).append answerBack)=point 2 ((moved q).append answerBack) ↔
    atEnd p=atEnd q := by
  rw [(common p 2).2.2.2,(common q 2).2.2.2]
  change atEnd (rest::p)=atEnd (rest::q) ↔ _
  rw [equal,equal,(vacancy p).1,(vacancy q).1,(vacancy p).2,(vacancy q).2]
  omega

theorem different (p : Tape) : point 2 ((moved p).append answerBack)≠atEnd p := by
  rw [(common p 2).2.2.2]
  intro h
  have k := ((equal _ _).mp h).1
  rw [(vacancy p).1] at k
  omega

theorem paid (p : Tape) :
    Seeker.Persistence307.paid 1 Reopen096.hr source ((moved p).append answerBack)
      (finalRoom ((rest::p).map cell)) ∧
    Seeker.Persistence307.paid 1 Reopen096.hr source ((done p).append waitOne)
      (finalRoom ((rest::p).map cell)) :=
  ⟨ReturnPass096.registered (home p),ReturnPass096.registered (wait p)⟩

end Astra.Moving048

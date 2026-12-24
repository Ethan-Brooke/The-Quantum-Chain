/-
name: APFVoid_A_history_with_the_three_reversal_noughts_can_be_brought_back_to_one_visit_made_up_with_vacant_ones_by_a_word_that_keeps_no_new_record_exactly_when_the_fourth_holds
title: A history with the three reversal noughts can be brought back to one visit made up with vacant ones by a word that keeps no new record exactly when the fourth holds
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 basic, size, reading, original, extend, bind, trip, answerIff, fourth, nontrivial.
note: That such a return is owed is not had from any source. P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheHistoryOfOneForwardVisitMadeUpWithVacantOnesThatOfSeveralAndAReturnFromTheOneToTheOther
import Theorems.Thm_APFVoid_A_finished_history_can_be_carried_to_the_reading_of_another_by_a_word_that_keeps_no_new_record_exactly_when_neither_edge_would_have_to_go_back
import Definitions.Def_APFVoid_OneFinishedHistoryCarriedToAnotherByAWordThatKeepsNoNewRecord

set_option autoImplicit false

noncomputable section

namespace Astra.Result047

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

theorem basic {t : Trace} (ne : 0<t.length) :
    (base t).length=t.length ∧ val (base t)=1 := by
  exact ⟨Balance046.length ne,by rw [base,value];norm_num⟩

theorem size (t : Trace) : (target t).length=t.length ∧ val (target t)=(t.count a:ℤ) :=
  ⟨Balance046.length (List.count_le_length),value _ _⟩

theorem reading (t : Trace) : atEnd (target t)=point 2 (finished t single single) :=
  (Divide047.paid _ _ _).mpr ((Isolated046.sameRoom _ _).mpr (size t))

theorem original (t : Trace) :
    finalRoom (slots t single single)=finalRoom ((target t).map cell) := by
  have eq : Spent096.same 2 (done (target t)) (finished t single single) := (Divide047.paid _ _ _).mp (reading t)
  rw [Spent096.terminal (Lone096.endAt _) (Diagonal096.completes _ _ _) 2
    (by rw [four];norm_num),or_iff_right (by rw [four];norm_num)] at eq
  exact eq.symm

theorem extend (t : Trace) (w : W) :
    point 2 ((finished t single single).append w)=point 2 ((done (target t)).append w) := by
  apply (Divide047.paid _ _ _).mpr
  intro g u
  simp only [Word.append_assoc]
  exact SameStop096.same (Diagonal096.completes _ _ _) (Lone096.endAt _) (original t) 2 _

theorem bind (t : Trace) : returns t ↔ free (target t) (base t) := by
  simp only [returns,free,original,extend]

theorem trip {t : Trace} (h : reversals t) (ne : 0<t.length) :
    Ends ((done (base t)).append (Flight047.flight 0 (2*(t.count a-1))))
      (slots t single single) := by
  obtain ⟨n,l,r⟩ := (Rounds096.balanced 2 four.ge t).mp h
  have f := basic ne
  have g := size t
  have u := r a
  have x := Flight047.coordinates (base t)
  have y := Flight047.coordinates (target t)
  unfold height at x y
  have j := (Flight047.passage (base t) (target t) 0 (2*(t.count a-1))).mpr
    ⟨by omega,by omega⟩
  exact ⟨by rw [original];exact j.1,j.2⟩

theorem answerIff {t : Trace} (h : reversals t) (ne : 0<t.length) :
    returns t ↔ check t := by
  obtain ⟨n,l,r⟩ := (Rounds096.balanced 2 four.ge t).mp h
  have f := basic ne
  have g := size t
  have u := r a
  have z : check t ↔ allOnce t := by rw [←RoundVoid096.exactly,and_iff_right h]
  rw [bind,iffOnward,z]
  unfold onward height
  constructor
  · intro k i
    have := r i
    omega
  · intro yes
    have := yes a
    omega

theorem fourth {t : Trace} (h : reversals t) (ne : 0<t.length) :
    returns t ↔ allOnce t := by
  rw [answerIff h ne,←RoundVoid096.exactly,and_iff_right h]

theorem nontrivial {t : Trace} (h : reversals t) (ne : 0<t.length) :
    free (base t) (target t) ∧
    (atEnd (base t)=atEnd (target t) ↔ allOnce t) := by
  obtain ⟨n,l,r⟩ := (Rounds096.balanced 2 four.ge t).mp h
  have f := basic ne
  have g := size t
  have u := r a
  rw [iffOnward,equal]
  unfold onward height
  refine ⟨by omega,?_,?_⟩
  · intro k i
    have := r i
    omega
  · intro k
    have := k a
    omega

end Astra.Result047

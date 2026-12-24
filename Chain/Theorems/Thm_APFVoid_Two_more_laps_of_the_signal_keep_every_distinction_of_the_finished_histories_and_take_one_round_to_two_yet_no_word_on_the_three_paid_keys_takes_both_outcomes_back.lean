/-
name: APFVoid_Two_more_laps_of_the_signal_keep_every_distinction_of_the_finished_histories_and_take_one_round_to_two_yet_no_word_on_the_three_paid_keys_takes_both_outcomes_back
title: Two more laps of the signal keep every distinction of the finished histories and take one round to two, yet no word on the three paid keys takes both outcomes back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 actual, detects, carry, lossless, zeroOne, oneTwo, noUndo.
note: The two laps are not named a hold. P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AFinishedHistoryWithTwoMoreLapsOfTheSignalAndTheHistoryOfVacantVisitsOnly
import Theorems.Thm_APFVoid_A_change_that_always_takes_an_earlier_reading_strictly_forward_cannot_take_a_later_one_back_and_one_question_at_thirty_eight_tells_one_round_from_two_at_four_records
import Theorems.Thm_APFVoid_A_return_by_any_word_on_the_three_paid_keys_that_still_tells_some_two_histories_apart_is_there_exactly_when_every_pair_met_once
import Definitions.Def_APFVoid_OneFinishedHistoryStrictlyBeforeAnotherAndACountThatRisesAlongThem
import Definitions.Def_APFVoid_AWordAfterWhichSomeTwoHistoriesAreStillToldApartAndAReturnOnTheThreePaidKeys

set_option autoImplicit false

noncomputable section

namespace Astra.Keep047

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

open Strict047 (one two twice)

open Flight047 (flight)

open Order047 (liveProbe)

open Reuse047 (varies)

theorem actual (p : Tape) :
    Executes step (moved p) source (room (R p) (S p+2)) ∧ charge (moved p)=keys := by
  have h := Lone096.endAt p
  have f := Flight047.run (R p) (S p) 0 2
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,h.1,?_⟩,?_⟩
  · rw [LapTests096.coordinates]
    exact f.1
  · rw [moved,charge_append,h.2,f.2,Finset.union_empty]

theorem detects (p q : Tape) (eq : point 2 (moved p)=point 2 (moved q)) :
    R p≤R q ∧ S p≤S q := by
  have use (w : Bool) (v : V3) (s : Bool) :
      runs (probe w v s) (room (R p) (S p+2)) ↔ runs (probe w v s) (room (R q) (S q+2)) := by
    have k := ((Divide047.paid _ _ _).mp eq) (.single (probe w v s))
    rw [liveProbe (actual p).1 (actual p).2,liveProbe (actual q).1 (actual q).2] at k
    exact k
  constructor
  · by_contra! h
    obtain ⟨s,j⟩ := TwoRouteCounts096.visible true (R p) (S p+2)
    exact TwoRouteCounts096.past true (R q) (S q+2) (R p) h s
      ((use true (diagonal (R p)) s).mp j)
  · by_contra! h
    obtain ⟨s,j⟩ := TwoRouteCounts096.visible false (R p) (S p+2)
    have k : S q+2<S p+2 := by omega
    exact TwoRouteCounts096.past false (R q) (S q+2) (S p+2) k s
      ((use false (diagonal (-((S p+2:ℕ):ℤ))) s).mp j)

theorem carry (p q : W) (h : point 2 p=point 2 q) (v : W) :
    point 2 (p.append v)=point 2 (q.append v) := by
  apply (Divide047.paid _ _ _).mpr
  intro g u
  rw [Word.append_assoc,Word.append_assoc]
  exact ((Divide047.paid _ _ _).mp h) _

theorem lossless (p q : Tape) :
    point 2 (moved p)=point 2 (moved q) ↔ atEnd p=atEnd q := by
  constructor
  · intro h
    have l := detects p q h
    have r := detects q p h.symm
    have a := Flight047.coordinates p
    have b := Flight047.coordinates q
    unfold height at a b
    rw [equal];omega
  · intro h
    exact carry _ _ h _

theorem zeroOne : point 2 (moved vacant)=atEnd one := by
  have x := Flight047.coordinates vacant
  have y := Flight047.coordinates one
  have a := Result047.basic (t:=visits 2) (by rw [LiveRounds096.number];decide)
  have b := LiveRounds096.number 2
  have u : vacant.length=8 := Balance046.length (by decide)
  have v : val vacant=0 := by rw [vacant,value];norm_num
  unfold height at x y
  unfold one at y
  have h := (Flight047.passage vacant one 0 2).mpr
    ⟨by unfold one;omega,by unfold one;omega⟩
  exact (Divide047.paid _ _ _).mpr (fun z => SameStop096.same h (Lone096.endAt _) rfl 2 z)

theorem oneTwo : point 2 (moved one)=atEnd two := by
  apply (Divide047.paid _ _ _).mpr
  exact fun z => SameStop096.same Strict047.price.2.1 (Lone096.endAt _)
    (Result047.original (visits 2)) 2 z

/-- Keeping every distinction in the image does not give a physical
    return. Even the following two inputs suffice. -/
theorem noUndo (w : W) (pay : charge w ⊆ keys) (y : Room)
    (go : Executes step w (finalRoom (slots (visits 2) single single)) y)
    (a : point 2 ((moved vacant).append w)=atEnd vacant)
    (b : point 2 ((moved one).append w)=atEnd one) : False := by
  have zero : point 2 ((done one).append w)=atEnd vacant :=
    (carry _ _ zeroOne w).symm.trans a
  have first : point 2 ((done two).append w)=atEnd one :=
    (carry _ _ oneTwo w).symm.trans b
  have k : varies w := by
    refine ⟨one,two,?_⟩
    rw [zero,first]
    intro z
    exact Strict047.price.2.2.1.2 (zeroOne.symm.trans (((lossless _ _).mpr z).trans oneTwo))
  have e : Reuse047.backPaid (visits 2) :=
    ⟨w,y,go,pay,(Result047.extend _ _).trans first,k⟩
  have h := (Reuse047.test Separation046.actual.2.1
    (by rw [LiveRounds096.number];decide)).mp e
  exact Separation046.actual.2.2 ((RoundVoid096.exactly _).mpr h).2

end Astra.Keep047

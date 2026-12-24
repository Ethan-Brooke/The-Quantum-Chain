/-
name: APFVoid_Reading_the_pair_already_on_the_book_leaves_every_answer_of_a_finished_comparison_alone_and_making_that_pair_again_loses_them_all_each_on_the_three_paid_keys
title: Reading the pair already on the book leaves every answer of a finished comparison alone, and making that pair again loses them all, each on the three paid keys
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 052, does the original merge on 096 forget a cancelled pair (Closet void/forget-096), 23 December 2026, 20:22. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 fees, repeatable, allowed, price, resetTask, service, erases, untouched.
note: The list of visits is made from the held experiment, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ReadingTheBookedPairAndMakingItAgain
import Theorems.Thm_APFVoid_One_common_word_on_the_three_paid_keys_hides_every_difference_of_the_finished_histories_or_none_and_with_the_references_lined_up_the_signed_readings_are_the_whole_numbers
import Definitions.Def_APFVoid_TwoHistoriesThatAgreeOnceVacantVisitsHaveLinedTheirReferencesUp

set_option autoImplicit false

noncomputable section

namespace Astra.Home052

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

open TwoRouteCounts096 (askHome room)

open APFOne.TicksBeforePair (site)

open EmissionMultiplicity (kept)

theorem fees : charge reset ⊆ keys ∧ charge ask ⊆ keys := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  decide +kernel

theorem repeatable (p : Tape) :
    Executes step ask (delivered p) (delivered p) := ⟨_,⟨by
      change (delivered p).1.1 (TiedGrid.pairRec (0,0) site false)=true
      rw [delivered,LapTests096.coordinates]
      rfl,rfl⟩,rfl⟩

theorem allowed (p : Tape) : Executes step reset (delivered p) (after p) := by
  have base : runs askHome (room 0 0) := by
    change TwoWaysGrid.gainPair false (TwoRouteCounts096.field 0 0 site site) ≠ TwoWaysGrid.zeroJ
    decide +kernel
  have par := LapTests096.even (p.map cell)
  have yes : ∃ y, Executes step reset (room (R p) (S p)) y :=
    (LapTests096.response (room (R p) (S p)) (room 0 0) (R p) (S p) 0 0
      rfl rfl rfl rfl par.1 par.2 reset fees.1).mpr ⟨_,_,⟨base,rfl⟩,rfl⟩
  obtain ⟨_,_,⟨h,_⟩,_⟩ := yes
  exact ⟨_,⟨by rw [delivered,LapTests096.coordinates]; exact h,rfl⟩,rfl⟩

theorem price (p : Tape) {w : W} {z : Room} (fee : charge w ⊆ keys)
    (h : Executes step w (delivered p) z) :
    Executes step ((done p).append w) source z ∧ charge ((done p).append w)=keys ∧
    InClass 1 gTwo source ⟨gTwo,(done p).append w⟩ := by
  have t := Lone096.endAt p
  have go := (executes_append step _ _ _ _).mpr ⟨_,t.1,h⟩
  have bill : charge ((done p).append w)=keys := by
    rw [charge_append,t.2,Finset.union_eq_left.mpr fee]
  exact ⟨go,bill,(Banks096.price bill _).mpr ⟨⟨_,go⟩,three.ge⟩⟩

theorem resetTask (p : Tape) :
    Seeker.Return.satisfies 1 Reopen096.hr (after p) := by
  have pair : (after p).1.1 (TiedGrid.pairRec (0,0) site false)=true := by
    change Function.update (delivered p).1.1 (TiedGrid.pairRec (0,0) site false) true (TiedGrid.pairRec (0,0) site false)=true
    rw [Function.update_self]
  have sides (i) : (dMarksTwo i).val (after p) = true := by
    change (LawsOfForm.value ((finalRoom (p.map cell)).2.1 i) || _) = true
    rw [ContactRun096.booked,Written096.initial i]
    rfl
  intro d hd
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hd
  rcases Finset.mem_insert.mp hv with eq | more
  · subst v; exact pair
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp more; exact sides i

theorem service (p : Tape) :
    Seeker.Persistence307.paid 1 Reopen096.hr source ((done p).append ask) (delivered p) ∧
    Seeker.Persistence307.paid 1 Reopen096.hr source ((done p).append reset) (after p) := by
  have h := price p fees.2 (repeatable p)
  have k := price p fees.1 (allowed p)
  exact ⟨ReturnPass096.registered (l:=p.map cell) ⟨h.1,h.2.1⟩,
    Seeker.Persistence307.budget le_rfl _ k.1 (resetTask p) k.2.1⟩

theorem erases (p q : Tape) (C : NNReal) :
    point C ((done p).append reset)=point C ((done q).append reset) :=
  Reuse047.lost p q reset fees.1 (.inl trivial) C

theorem untouched (p : Tape) (C : NNReal) :
    point C ((done p).append ask)=point C (done p) := by
  have k := price p fees.2 (repeatable p)
  have h := Lone096.endAt p
  exact (Divide047.paid _ _ _).mpr (fun u => SameStop096.same
    (w:=(done p).append ask) (l:=p.map cell) ⟨k.1,k.2.1⟩ h rfl C u)

end Astra.Home052

/-
name: APFVoid_With_a_fourth_key_one_fixed_probe_made_while_the_comparison_is_live_leaves_a_record_that_the_last_member_and_the_finish_do_not_take_away_and_it_can_be_read_again
title: With a fourth key one fixed probe made while the comparison is live leaves a record that the last member and the finish do not take away, and it can be read again
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 051, can an earlier answer survive the last member of a merge on 096 (Closet void/early-096), 23 December 2026, 20:03, in the layout of its Standalone051. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 cost, runsAt, after, paidIff, retained.
note: The probe writes on the grid and is not said to disturb nothing. The word is put in once, before the last member, and is the same for all that is compared. The list of visits is made from the held experiment. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AProbeAtEighteenTheReadOfItsRecordAndAComparisonInterruptedByIt
import Theorems.Thm_APFVoid_A_word_put_into_a_comparison_on_096_before_its_last_visits_is_charged_the_three_paid_keys_and_its_own_and_what_remains_runs_on_from_the_live_cut_as_before
import Definitions.Def_APFVoid_AComparisonWithAWordPutInBeforeItsLastVisits

set_option autoImplicit false

noncomputable section

namespace Astra.Store051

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

open Tail051 (move)

open Live051 (mid)

open TicksBeforePair (site)

theorem cost (q : Bool) (p r : Tape) : (charge (path q p r)).card=4 := by
  have same : charge (Word.single (read q))=charge (Word.single (hit q)) := rfl
  have k := TwoRouteCounts096.probeFee [] false (diagonal (-(18:ℤ))) q
  rw [charge_append,(TwoRouteCounts096.supplied []).2] at k
  rw [path,charge_append,Live051.paid,charge_append,charge_append,same,
    ←Finset.union_assoc,←Finset.union_assoc,
    Finset.union_eq_left.mpr (Finset.Subset.trans (Tail051.cost r) Finset.subset_union_left),
    Finset.union_assoc,Finset.union_idempotent]
  exact k

theorem runsAt (p : Tape) (q : Bool) :
    InClass 2 gTwo source ⟨gTwo,(done p).append (.single (hit q))⟩ ↔
    runs (hit q) (mid p) := by
  have j := Lone096.endAt p
  unfold hit
  rw [Order047.liveProbe j.1 j.2]
  rfl

theorem after (p r : Tape) (q : Bool) (h : runs (hit q) (mid p)) :
    ∃ z, Executes step ((Word.single (hit q)).append ((move r).append (.single (read q)))) (mid p) z ∧
      z.1.1 (addr q)=true := by
  let t := act (hit q) (mid p)
  obtain ⟨F,a,_⟩ := Tail051.finishMoves r
  obtain ⟨z,k,_⟩ := (a (Insert051.exit p r)).2 t rfl
  have b : z.1.1 (addr q)=true := by
    rw [(a k).1]
    change Function.update (mid p).1.1 (addr q) true (addr q)=true
    exact Function.update_self _ _ _
  refine ⟨z,(executes_append step _ _ _ _).mpr ⟨t,⟨_,⟨h,rfl⟩,rfl⟩,
    (executes_append step _ _ _ _).mpr ⟨z,k,⟨_,⟨b,rfl⟩,rfl⟩⟩⟩,b⟩

theorem paidIff (p r : Tape) (q : Bool) :
    InClass 2 gTwo source ⟨gTwo,path q p r⟩ ↔
    InClass 2 gTwo source ⟨gTwo,(done p).append (.single (hit q))⟩ := by
  rw [runsAt,path,Live051.test p 2 (by rw [four];norm_num)]
  constructor
  · rintro ⟨⟨z,h⟩,_⟩
    obtain ⟨_,⟨_,⟨v,_⟩,_⟩,_⟩ := (executes_append step _ _ _ _).mp h
    exact v
  · intro h
    obtain ⟨z,k,_⟩ := after p r q h
    refine ⟨⟨_,k⟩,?_⟩
    have g := cost q p r
    rw [path,charge_append,Live051.paid] at g
    unfold calibration
    rw [four,g]
    norm_num

theorem retained (p r : Tape) (q : Bool) (h : InClass 2 gTwo source ⟨gTwo,path q p r⟩) :
    ∃ z, Executes step (path q p r) source z ∧ z.1.1 (addr q)=true ∧
      z.2=EmissionMultiplicity.kept.2 := by
  obtain ⟨z,k⟩ := h.1
  refine ⟨z,k,?_⟩
  obtain ⟨_,_,a⟩ := (executes_append step _ _ _ _).mp k
  obtain ⟨_,_,b⟩ := (executes_append step _ _ _ _).mp a
  obtain ⟨t,c,d⟩ := (executes_append step _ _ _ _).mp b
  obtain ⟨u,_,f⟩ := (executes_append step _ _ _ _).mp c
  obtain ⟨_,⟨yes,rfl⟩,e⟩ := d
  change t=z at e
  subst z
  refine ⟨yes,?_⟩
  rw [((LineWire096.endTest _ _).mp f).2]

end Astra.Store051

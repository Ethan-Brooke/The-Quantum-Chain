/-
name: APFSeeker_No_one_hold_that_goes_with_the_common_knock_agrees_at_gate_three_with_that_inspection_on_both_a_paid_cut_and_the_same_cut_half_a_turn_on
title: No one hold that goes with the common knock agrees at gate three with that inspection on both a paid cut and the same cut half a turn on
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 363 (Closet seeker/363), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. matched, common_outputs: the ends as holds, and the common half turn.
 2. one_probe: if a hold did agree at one gate on two opposite starts, all later words would agree and the crossing would be safe.
 3. incompatible, named: here none does, on both original launches.
note: That what a ring does early should come from such a hold is a premise, and the service does not ask for it. On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_WhatTheOutputsShowAtACutAndWhetherAHoldFitsTheInspection
import Theorems.Thm_APFSeeker_From_two_paid_cuts_half_a_turn_apart_the_start_that_both_orders_share_and_then_one_fixed_inspection_leaves_nothing_by_which_any_later_word_could_tell_them
import Theorems.Thm_APFSeeker_Both_ends_are_holds_of_the_two_rings_outputs_that_go_with_the_common_knock_and_one_order_tried_on_two_opposite_starts_tells_as_much_as_both_orders_on_one
import Definitions.Def_APFSeeker_TheOppositePreparationTheCommonHalfTurnAndTheInspection
import Definitions.Def_APFSeeker_TheOutputsOfAFixedRingAndAMovingOneAndTheTwoTurnsAsHolds

set_option autoImplicit false

namespace Order363

open CausalOrder

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open APFSib.MobiusOccupant.ContextHoldReach (Outs cknock)

open PhaseRetention (Motion uptake permits recoverable)

theorem matched (p : paid C hr x w s) (b : Bool) :
    view (result s b) = rotate b (view s) := by
  obtain ⟨_,_,_,_,r,u⟩ := performed p b
  unfold view
  rw [r,u]
  exact represented _ _ (p.2.2.1.2.2 1) b

/-- Where a source supplies a common-knock-compatible operation, matching
    just its gate 3 at one probe order on the opposite origins suffices.
    The correspondence to the physical probe is an explicit premise. -/
theorem one_probe (p : Active C hr x w s) (h0 : held (bank s.2 0))
    {u : St} {n : ℕ} (h : Motion u n (bank s.2 1)) (a : uptake (bank s.2 1))
    (F : Outs 2 → Outs 2) (hf : Compatible F)
    (first : F (output (bank s.2 0) u) (1,false) =
      Blank362.read3 false (CompletionStudy.flip (bank s.2 1)))
    (second : F (cknock (cknock (output (bank s.2 0) u))) (1,false) =
      Blank362.read3 false (twin (CompletionStudy.flip (bank s.2 1)))) :
    Blank362.sameFutures C x (Blank362.branch w false) (Blank362.branch w true) ∧
      permits (bank s.2 1) ∧ recoverable (CompletionStudy.flip (bank s.2 1)) := by
  have f := Blank362.forecast_ready h a
  have both := (Blank362.checks_on_reached f).1
  rw [half_law hf,first] at second
  have diff : Blank362.read3 false (twin (CompletionStudy.flip (bank s.2 1))) ≠
      Blank362.read3 false (CompletionStudy.flip (bank s.2 1)) := by
    rw [← second]
    exact (by decide : ∀ b : Bool, (!b) ≠ b) _
  have agree3 := (one_order _ both.2).mpr diff
  have st := (Blank362.test_iff f).mpr ⟨PhaseRetention.wakes a,agree3⟩
  have j := Blank362.joint_test p h0 h a
  have agree := j.2.1.mpr st
  exact ⟨j.1.mp agree,j.2.2.1.mp agree,j.2.2.2.mp agree⟩

theorem common_outputs (p : paid C hr x w s) :
    view (common s) = cknock (cknock (view s)) := by
  obtain ⟨_,_,e,f⟩ := both_prepared p
  unfold view
  rw [e,f]
  have a : ∀ (z : St), held z → ∀ j : Bool,
      (twin z).2 (if j then 7 else 3) = !(z.2 (if j then 7 else 3)) := by
    intro z hz
    rcases OwnMotion.four z hz with rfl|rfl|rfl|rfl <;> decide
  funext q
  rw [common_half]
  obtain ⟨i,j⟩ := q
  fin_cases i
  · exact a (bank s.2 0) (p.2.2.1.2.2 0) j
  · exact a (bank s.2 1) (p.2.2.1.2.2 1) j

/-- On the common first four instructions followed by the first test
    alone, even this one-bit correspondence fails on actual paid inputs. -/
theorem incompatible (p : paid C hr x w s) : ¬fits s := by
  obtain ⟨q,_,_,v⟩ := both_prepared p
  have k := (inspected q).2.2.2.2.2
  have h : held (bank s.2 1) := p.2.2.1.2.2 1
  rw [v,← (collapse _ h).2.1] at k
  have e : view (seenAt (common s)) (1,false) = view (seenAt s) (1,false) :=
    congrArg (fun z : St => z.2 3) (k.trans (inspected p).2.2.2.2.2.symm)
  rintro ⟨F,hf,d,g⟩
  rw [common_outputs p,half_law hf,d,e] at g
  exact (by decide : ∀ b : Bool, (!b) ≠ b) _ g

open Seeker.Prediction312 (respects)

open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

/-- Both original launches, the actual registered service, its designated
    carrier, the keeper, the whole task and the settled cut before any fork. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := respects hc
    let x := start site b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord ∧
    Executes step sameWord.1.2 x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    Seeker.Return.cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).1.2 (flatWrite named83) (flatFinish named83) ∧
    Seeker.Return.satisfies C hr (flatFinish named83) ∧
    paid C hr x serveThenSettle89 (afterService89 named83) ∧
    let s := afterService89 named83
    let w := serveThenSettle89
    (∀ k, paid C hr x (extend w k) (result s k) ∧
      view (result s k) = rotate k (view s) ∧
      Blank362.sameFutures C x w (extend (extend w k) (!k))) ∧
    ¬Blank362.sameFutures C x (extend w false) (extend w true) ∧
    paid C hr x (seenW w) (seenAt s) ∧
    paid C hr x (seenW (commonW w)) (seenAt (common s)) ∧ ¬fits s := by
  obtain ⟨a,c,d,e,f,g,h,i,p,_⟩ := Blank362.named C hc b
  exact ⟨a,c,d,e,f,g,h,i,p,fun k => ⟨(performed p k).2.2.1,matched p k,(undone p k).2.2⟩,
    (distinction p).2.1,(inspected p).2.2.1,(inspected (both_prepared p).1).2.2.1,
    incompatible p⟩

end Order363

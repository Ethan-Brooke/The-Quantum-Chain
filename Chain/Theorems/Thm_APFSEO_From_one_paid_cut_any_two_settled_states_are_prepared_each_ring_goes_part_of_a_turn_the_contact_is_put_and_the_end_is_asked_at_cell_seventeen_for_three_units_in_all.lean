/-
name: APFSEO_From_one_paid_cut_any_two_settled_states_are_prepared_each_ring_goes_part_of_a_turn_the_contact_is_put_and_the_end_is_asked_at_cell_seventeen_for_three_units_in_all
title: From one paid cut any two settled states are prepared, each ring goes part of a turn, the contact is put, and the end is asked at cell seventeen, for three units in all
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When does one turn change another?" (Closet apf-seo/time-contact-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. steer, prepare: any pair of settled states.
 2. tested, reading17, observe: what the trial comes to and its bill.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ATrialOfTheContactAfterSomeRoundsOnEachRingAndTheQuestionAtCellSeventeen
import Theorems.Thm_APFSEO_That_contact_is_one_free_wire_on_the_live_service_and_does_to_the_two_rings_just_what_it_says
import Definitions.Def_APFSEO_TheTwoRingsOfARoomAndTheContactPutToThem

set_option autoImplicit false

namespace ContactStudy

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation

open APFOne hiding St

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

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open Seeker.Prediction312 (respects)

open Blank362 (checkEnd realize)

theorem steer (a b : St) (ha : held a) (hb : held b) :
    ∃ n : Fin 4, CompletionStudy.trace a (times n.val) = b := by
  rcases four a ha with rfl|rfl|rfl|rfl <;>
    rcases four b hb with rfl|rfl|rfl|rfl <;> decide +kernel

theorem prepare (p : paid C hr x w s) (a b : St) (ha : held a) (hb : held b) :
    ∃ l : List Lead, paid C hr x (w.append (appendW l)) (actW s l) ∧
      rings (actW s l) = (a,b) := by
  obtain ⟨i,hi⟩ := steer _ a (p.2.2.1.2.2 0) ha
  obtain ⟨j,hj⟩ := steer _ b (p.2.2.1.2.2 1) hb
  let f := (times i.val).map (wire 0)
  let g := (times j.val).map (wire 1)
  have z := start_active p
  have q := (all_prefixes z f).2
  have h : rings (actW s (f ++ g)) = (a,b) := by
    have e : actW s (f ++ g) = actW (actW s f) g := by simp [actW]
    rw [e]
    unfold rings g
    rw [bank_list q,bank_list q]
    simp only [if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    unfold f
    rw [bank_list z,bank_list z]
    exact Prod.ext hi hj
  refine ⟨f ++ g,(paid_iff (all_prefixes z _).2).mpr ?_,h⟩
  change held (rings (actW s (f ++ g))).1 ∧ held (rings (actW s (f ++ g))).2
  rw [h]
  exact ⟨ha,hb⟩

theorem tested (p : paid C hr x w s) (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) (b : Bool) :
    Active C hr x (trial i j b w) (lastRoom i j b s) ∧
    rings (lastRoom i j b s) = prediction i j b (rings s) := by
  let t := put (actW s (pre i j))
  have z := start_active p
  have r : rings t = route (pulse i (bank s.2 0),pulse j (bank s.2 1)) := by
    unfold t
    rw [action]
    congr 1
    simpa only [pre,actW,List.foldl_append] using before_contact z i j hi hj
  have q := live_contact (all_prefixes z (pre i j)).2
  have a := (all_prefixes q (tailA.map (wire 0))).2
  obtain ⟨c,d⟩ := realize a (Blank362.schedule b)
  rw [bank_list q] at c d
  refine ⟨(all_prefixes q (post b)).2,?_⟩
  have e : lastRoom i j b s = actW (actW t (tailA.map (wire 0))) (tailB b) := by
    simp [lastRoom,t,post,actW]
  rw [e]
  change _ = (CompletionStudy.trace (route (pulse i (bank s.2 0),pulse j (bank s.2 1))).1 tailA,
    checkEnd b (route (pulse i (bank s.2 0),pulse j (bank s.2 1))).2)
  rw [← r]
  exact Prod.ext c d

-- Same proof as Seeker 362, reading the other output.

open Seeker.Families090 (cellTest90 cellTestKeys90 cellTestRuns90)

theorem reading17 (p : paid C hr x w s) :
    (sees17 C x w ↔ (bank s.2 1).2 7 = true) ∧
    charge (w.append test17) = keys ∧ ∀ ε, bill86 ε (w.append test17) = 3*ε := by
  have cert : charge test17 ⊆ keys := cellTestKeys90 17
  have combined := Finset.union_eq_left.mpr cert
  have price : charge w = keys := p.2.2.2.1
  have cap0 : calibration gTwo (charge w) ≤ APFOne.cap C gTwo := p.2.1.2
  rw [price] at cap0
  have total : charge (w.append test17) = keys := by rw [charge_append,price,combined]
  have small : calibration gTwo (charge test17) ≤ APFOne.cap C gTwo :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card cert)) cap0
  have enough : calibration gTwo (keys ∪ charge test17) ≤ APFOne.cap C gTwo := by
    rw [combined]; exact cap0
  have tail := p.2.2.2.2.2 test17
  have room := cellTestRuns90 C s 17
  exact ⟨tail.trans ((and_congr_right (fun _ => iff_of_true enough small)).trans room),
    total,Seeker.Service097.priced97 _ total⟩

theorem observe (p : paid C hr x w s) (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4)
    (b : Bool) (a v : Rings) (h : rings s = a) (e : prediction i j b a = v)
    (ha : held v.1) (hb : held v.2) :
    receipt C hr x w s i j b v := by
  obtain ⟨q,g⟩ := tested p i j hi hj b
  rw [h,e] at g
  have l : bank (lastRoom i j b s).2 0 = v.1 := congrArg Prod.fst g
  have r : bank (lastRoom i j b s).2 1 = v.2 := congrArg Prod.snd g
  have z := (paid_iff q).mpr ⟨by rw [l]; exact ha,by rw [r]; exact hb⟩
  obtain ⟨o,t⟩ := reading17 z
  refine ⟨z,g,?_,t⟩
  rw [← r]
  exact o

end ContactStudy

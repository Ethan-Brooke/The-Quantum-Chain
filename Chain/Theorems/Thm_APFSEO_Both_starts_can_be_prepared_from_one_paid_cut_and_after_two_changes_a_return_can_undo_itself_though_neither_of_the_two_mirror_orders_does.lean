/-
name: APFSEO_Both_starts_can_be_prepared_from_one_paid_cut_and_after_two_changes_a_return_can_undo_itself_though_neither_of_the_two_mirror_orders_does
title: Both starts can be prepared from one paid cut, and after two changes a return can undo itself though neither of the two mirror orders does
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When do two update orders count as the same turn?" (Closet apf-seo/time-one-step-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. paired_test: the pair of trials, from one source.
 2. two_updates: the control.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSEO_If_each_crossing_wakes_the_ring_and_one_fixed_order_keeps_opposite_starts_apart_the_ring_settles_to_its_count_of_knocks_and_on_the_service_this_is_seen_in_what_may_follow
import Definitions.Def_APFSEO_HistoriesInWhichOneFixedOrderKeepsOppositeStartsApartAtEachCrossing

set_option autoImplicit false

namespace OneStep

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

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

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

/-- Construct the two trials from one paid source. The second uses the
    already available half turn before the reflected history. -/
theorem paired_test (p : paid C hr x w s) {y : St} {n : ℕ}
    (m : Motion (bank s.2 1) n y) (a : uptake y) :
    ∃ l k : List Lead,
      let u := actW s l
      let t := actW s k
      let v := w.append (appendW l)
      let j := w.append (appendW k)
      Executes step (appendW l) s u ∧ Executes step (appendW k) s t ∧
      charge (appendW l) = ∅ ∧ charge (appendW k) = ∅ ∧
      Active C hr x v u ∧ Active C hr x j t ∧
      bank u.2 1 = y ∧ bank t.2 1 = twin y ∧
      bank u.2 0 = bank s.2 0 ∧ bank t.2 0 = bank s.2 0 ∧
      (∀ b, paid C hr x (branch v b) (actW u (offered b)) ∧
            paid C hr x (branch j b) (actW t (offered b))) ∧
      (∀ b, (sameFutures C x (branch v false) (branch v true) ↔
          ¬sameFutures C x (branch v b) (branch j b)) ∧
          (sameFutures C x (branch v false) (branch v true) ↔
          ∃ f, realizes (bank s.2 0) (knock^[n] (bank s.2 1)) y b f)) := by
  obtain ⟨_,_,p',d,e⟩ := prepare p
  obtain ⟨l,r,h,u,g,q,f⟩ := prepare_cut p m rfl
  obtain ⟨j,_,_,_,_,v,z⟩ := prepare_cut p' (reflected_motion m) e
  let k := PhaseRetention.pairWord ++ j
  have vy : bank (actW s k).2 1 = twin y := by unfold k; rw [act_append]; exact z
  have vr : bank (actW s k).2 0 = bank s.2 0 := by
    unfold k
    rw [act_append]
    exact v.trans d
  obtain ⟨t,c⟩ := all_prefixes (start_active p) k
  have q0 : held (bank (actW s l).2 0) := by rw [q]; exact p.2.2.1.2.2 0
  have r0 : held (bank (actW s k).2 0) := by rw [vr]; exact p.2.2.1.2.2 0
  have left : Motion (bank s.2 1) n (bank (actW s l).2 1) := by rw [f];exact m
  have right : Motion (twin (bank s.2 1)) n (bank (actW s k).2 1) := by
    rw [vy]
    exact reflected_motion m
  have al : uptake (bank (actW s l).2 1) := by rw [f];exact a
  have ar : uptake (bank (actW s k).2 1) := by rw [vy];exact flip_uptake a
  refine ⟨l,k,r,t,h,suffix_empty _,u,c,f,vy,q,vr,?_,?_⟩
  · intro b
    exact ⟨(available u q0 (forecast_ready left al) b).2.2.1,
      (available c r0 (forecast_ready right ar) b).2.2.1⟩
  · intro b
    have T := (one_action u q0 left al b).1
    rw [q,f] at T
    exact ⟨exchange_test u c (g.trans (Blank362.grid s k).symm) q0 (vr.trans q.symm)
      (by rw [vy,f]) left al b,T⟩

/-- At exactly two prior updates the fixed full return on the same
    pre-crossing state is reversible. Neither reflected schedule is. -/
theorem two_updates (p : paid C hr x w s) :
    let z := bank s.2 1
    let r := bank s.2 0
    let l := program (List.replicate 5 full)
    paid C hr x (w.append (appendW l)) (actW s l) ∧
    bank (actW s l).2 1 = twin z ∧
    fixedReturn (twin z) = z ∧
    (∀ b, ¬ ∃ f : Hold 2, realizes r (knock z) (pulse 2 z) b f) := by
  have h : held (bank s.2 1) := p.2.2.1.2.2 1
  have m : Motion (bank s.2 1) 1 (pulse 2 (bank s.2 1)) :=
    (histories _ _ _).mpr ⟨_,gate_run (History.start h) h 2 (by decide)⟩
  have a := (fixed_result _ h).2.2.2.2.1
  refine ⟨(fixed_paid p).1,(fixed_paid p).2.2,?_,?_⟩
  · exact (fixed_result _ (held_twin _ h)).1.trans (twin_twice _)
  · intro b
    exact mt (hold_iff m (forecast_ready m a) a _ b).mp (fixed_fails _ h)

end OneStep

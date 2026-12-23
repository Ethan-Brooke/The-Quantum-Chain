/-
name: APFSEO_If_a_rule_goes_by_the_pair_alone_treats_the_rings_alike_and_always_changes_something_two_rings_that_start_alike_change_alike_and_each_episode_is_one_common_knock
title: If a rule goes by the pair alone, treats the rings alike and always changes something, two rings that start alike change alike, and each episode is one common knock
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two interacting rings remember a common origin?" (Closet apf-seo/time-shared-origin-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. silent, same_gate_values, common_change, lockstep: in step at every cut.
 2. example_rule, carried: there is such a rule, for any number of episodes.
 3. one_change, different_read: one missed contact shows at gate three.
note: That the rule is such is supplied. The guard on the contact and when it is tried are supplied. On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ARuleForTwoRingsThatTreatsThemAlikeAndAlwaysChangesSomething
import Theorems.Thm_APFSEO_On_the_paid_service_rings_prepared_alike_settle_alike_if_they_keep_to_one_change_may_run_on_if_two_are_allowed_and_may_come_apart_if_four_are_each_for_three_units
import Theorems.Thm_APFSEO_While_two_rings_numbers_of_changes_differ_by_three_at_most_they_settle_as_far_apart_as_they_started_and_with_no_such_bound_one_end_is_reached_from_every_pair_of_starts
import Definitions.Def_APFSEO_WhatARunOnTheServiceLeavesAndWhatItCosts
import Definitions.Def_APFSEO_HowManyQuarterTurnsOneRingIsAheadOfTheOther

set_option autoImplicit false

namespace SharedOrigin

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

open ContactStudy (Rings pendingBit allow checkedRoute trigger relay receptive reached)

open SerialContact (Click fire run valid advance moves misses path countA countB jointRest)

open ContactStudy (rings)

theorem silent (a : St) : checkedRoute (diagonal a) = diagonal a := by
  have q : allow a a = false := by
    unfold allow
    cases pendingBit a <;> rfl
  simp [checkedRoute,diagonal,q,relay]

theorem same_gate_values {g h : Gates} {d : Bool}
    (q : checkedRoute ((d,g),(d,h)) = (checkedRoute ((d,g),(d,h))).swap) : g = h := by
  have r := congrArg (fun t : Rings => t.1.2) q
  change (relay (allow (d,h) (d,g)) (d,g)).2 = (relay (allow (d,g) (d,h)) (d,h)).2 at r
  rw [ContactStudy.relayGates,ContactStudy.relayGates] at r
  exact r

/-- The input equality is literal equality of ring coordinates. The rule
    has access to only the current pair and must commute with exchange. -/
theorem common_change (a : St) (ha : held a) (k : ℕ) (hk : k < 4)
    (F : Rings → Rings) (e : neutral F)
    (p : nextBatch (diagonal (pulse k a)) (F (diagonal (pulse k a)))) :
    F (diagonal (pulse k a)) = diagonal (pulse (k+1) a) := by
  have v : F (diagonal (pulse k a)) = (F (diagonal (pulse k a))).swap := e (diagonal (pulse k a))
  obtain ⟨g,h,l,_,d,t⟩ := p
  rw [t] at v
  have eq : g = h := same_gate_values v
  subst h
  obtain ⟨i,s⟩ := one_enabled a ha k hk
  have force : g = eightStep (pulse k a).1 (pulse k a).2 := forced_update s l (d.elim id id)
  rw [t,force]
  exact silent (pulse (k+1) a)

theorem lockstep (a : St) (ha : held a) (F : Rings → Rings)
    (e : neutral F) (p : responsive F) (k : ℕ) (hk : k ≤ 4) :
    F^[k] (fire (a,a)) = diagonal (pulse k a) := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    exact common_change a ha i hk F e (p a ha i hk)

theorem example_rule : neutral full ∧ responsive full := by
  refine ⟨fun _ => rfl,?_⟩
  intro a ha k hk
  exact ⟨_,_,fun _ => Or.inr rfl,fun _ => Or.inr rfl,Or.inl (before_rest a ha k hk),rfl⟩

theorem carried (a : St) (ha : held a) (F : Rings → Rings)
    (e : neutral F) (p : responsive F) (n : ℕ) :
    (episode F)^[n] (a,a) = diagonal (knock^[n] a) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    exact lockstep _ (all_counts _ ha k).2 F e p 4 le_rfl

theorem one_change :
    wait7.map (fun c => (c.1,c.2.1)) = now7.map (fun c => (c.1,c.2.1)) ∧
    lead 1 wait7 ∧ valid (fire (z1,z1)) wait7 = true ∧ misses wait7 = 1 ∧
    run (fire (z1,z1)) wait7 = (z2,z2) ∧
    legal (fire (z1,z1)) now7 ∧ run (fire (z1,z1)) now7 = SerialContact.hub :=
  ⟨by decide,finite_lead (by decide +kernel),by decide +kernel,by decide,by decide +kernel,
    ⟨by decide +kernel,by decide,finite_lead (by decide +kernel)⟩,by decide +kernel⟩

theorem different_read (p : paid C hr x w s) (e : rings s = (z1,z1)) :
    ∃ r, (now7 ++ r).length = 16 ∧
      receipt C hr x w s (now7 ++ r) z3 z3 ∧ receipt C hr x w s wait7 z2 z2 ∧
      ¬answer C x (SerialContact.trial w s (now7 ++ r)).1 ∧
      answer C x (SerialContact.trial w s wait7).1 := by
  obtain ⟨_,_,_,_,late,now,_⟩ := one_change
  obtain ⟨r,h,q⟩ := from_prefix (by decide) p e now7 now
  have l := with_probe p (l := wait7) (by decide : held z2) (by decide : held z2)
    (by rw [e]; exact late)
  have a := (Blank362.reading q.1).1
  have b := (Blank362.reading l.1).1
  have g : bank (SerialContact.trial w s (now7 ++ r)).2.2 1 = z3 := congrArg Prod.snd q.2.1
  have t : bank (SerialContact.trial w s wait7).2.2 1 = z2 := congrArg Prod.snd l.2.1
  rw [g] at a
  rw [t] at b
  exact ⟨r,h.2.1,q,l,fun v => Bool.false_ne_true (a.mp v),b.mpr rfl⟩

end SharedOrigin

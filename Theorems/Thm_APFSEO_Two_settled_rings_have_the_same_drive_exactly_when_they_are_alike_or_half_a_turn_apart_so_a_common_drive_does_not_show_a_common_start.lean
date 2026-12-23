/-
name: APFSEO_Two_settled_rings_have_the_same_drive_exactly_when_they_are_alike_or_half_a_turn_apart_so_a_common_drive_does_not_show_a_common_start
title: Two settled rings have the same drive exactly when they are alike or half a turn apart, so a common drive does not show a common start
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two interacting rings remember a common origin?" (Closet apf-seo/time-shared-origin-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. binary, binary_preserved, two_clocks: drives agree by eights of changes, and rings by sixteens.
 2. positive_control, actual_control: two rings half a turn apart that keep a common drive, on the service.
note: The guard on the contact and when it is tried are supplied. On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_EightChangesFromTwoOppositeStarts
import Theorems.Thm_APFSEO_If_a_rule_goes_by_the_pair_alone_treats_the_rings_alike_and_always_changes_something_two_rings_that_start_alike_change_alike_and_each_episode_is_one_common_knock
import Definitions.Def_APFSEO_ARuleForTwoRingsThatTreatsThemAlikeAndAlwaysChangesSomething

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

/-- A shared Boolean drive is strictly weaker than sharing a settled phase. -/
theorem binary {a b : St} (ha : held a) (hb : held b) :
    a.1 = b.1 ↔ a = b ∨ knock (knock a) = b := by
  rcases four _ ha with rfl|rfl|rfl|rfl <;>
    rcases four _ hb with rfl|rfl|rfl|rfl <;> decide

theorem binary_preserved {a b y z : St} {l : List Click} (ha : held a) (hb : held b)
    (v : valid (fire (a,b)) l = true) (e : run (fire (a,b)) l = (y,z))
    (hy : held y) (hz : held z) (small : closeBy 3 l) : y.1 = z.1 ↔ a.1 = b.1 := by
  rw [binary hy hz,binary ha hb]
  exact or_congr (inherited ha hb v e hy hz small) (offset_back ha hb v e hy hz small 2)

theorem two_clocks {a y z : St} {l : List Click} (ha : held a)
    (v : valid (fire (a,a)) l = true) (e : run (fire (a,a)) l = (y,z))
    (hy : held y) (hz : held z) :
    (y.1 = z.1 ↔ countA l % 8 = countB l % 8) ∧
    (y = z ↔ countA l % 16 = countB l % 16) := by
  have eq := reunion ha v e hy hz
  obtain ⟨m,n,_,_⟩ := SerialContact.clock_reading ha ha v e hy hz
  have h := shifted ha ha v e hy hz (p := 0) (by rfl) 2
  change knock (knock y) = z ↔ _ at h
  refine ⟨?_,eq⟩
  rw [binary hy hz,eq,h]
  omega

theorem positive_control :
    z0.1 = z2.1 ∧ z0 ≠ z2 ∧ legal (fire (z0,z2)) oppositeStart ∧
    run (fire (z0,z2)) oppositeStart = (z1,z3) ∧
    z1.1 = z3.1 ∧ z1 ≠ z3 :=
  ⟨rfl,by decide,⟨by decide +kernel,rfl,finite_lead (by decide +kernel)⟩,
   by decide +kernel,rfl,by decide⟩

theorem actual_control (C : NNReal) (hc : 1 ≤ C) (d : Bool) :
    ∃ k : List Lead,
      let y := start site d named83
      let w := serveThenSettle89.append (appendW k)
      let t := actW (afterService89 named83) k
      paid C (respects hc) y w t ∧ rings t = (z0,z2) ∧
      receipt C (respects hc) y w t oppositeStart z1 z3 := by
  obtain ⟨k,p,e⟩ := ContactStudy.prepare (named_start C hc d) z0 z2 (by decide) (by decide)
  exact ⟨k,p,e,with_probe p (by decide) (by decide)
    (by rw [e];exact positive_control.2.2.2.1)⟩

end SharedOrigin

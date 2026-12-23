/-
name: APFSEO_Where_two_rings_are_equal_no_rule_that_goes_by_the_pair_alone_and_treats_the_rings_alike_can_pick_one_of_them_to_change_and_the_only_such_change_is_both_at_once
title: Where two rings are equal no rule that goes by the pair alone and treats the rings alike can pick one of them to change, and the only such change is both at once
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "One check apart" (Closet apf-seo/time-selection-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. tied_cut, no_fixed_output, no_symmetric_selector: after six changes the rings are equal and one gate is open on each.
 2. simultaneous, timing_change: both at once; and what the contact does between them.
note: A rule with a memory, or a third thing that is not alike, is not shut out. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TwoRingsEqualAfterThreeChangesEachAndWhatCanComeNext
import Theorems.Thm_APFSEO_From_every_pair_of_settled_starts_twelve_of_the_sixteen_pairs_of_settled_ends_are_reached_with_no_contact_missed_and_the_other_four_with_one_missed

set_option autoImplicit false

namespace SerialContact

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

theorem tied_cut :
    valid (fire (z1,z1)) initialSix = true ∧ run (fire (z1,z1)) initialSix = balanced ∧
    misses initialSix = 0 ∧
    (∀ c : Click, moves balanced c = true ↔ c.2.1 = 7) ∧
    pendingBit balanced.1 = true ∧ pendingBit balanced.2 = true ∧
    checkedRoute balanced = balanced := by decide +kernel

theorem no_fixed_output : ∀ c : Click, moves balanced c = true → c.2.2 = false →
    (advance balanced c).swap ≠ advance balanced c := by decide +kernel

/-- Equivariance is required on the pair alone. A rule using hidden
    history, a third asymmetric input or an ordering convention can escape. -/
theorem no_symmetric_selector (f : Rings → Rings)
    (e : ∀ u, f u.swap = (f u).swap) : ¬ serialNext balanced (f balanced) := by
  rintro ⟨c,h,k,d⟩
  have s := e balanced
  rw [show balanced.swap = balanced from rfl,d] at s
  exact no_fixed_output c h k s.symm

/-- On this equal input, there is a unique exchange-invariant nonempty
    next subset of enabled changes if a simultaneous update is allowed. -/
theorem simultaneous : ∀ ij : Bool × Bool, ij ≠ (false,false) →
    ((parallelStep balanced ij).swap = parallelStep balanced ij ↔ ij = (true,true)) ∧
    (ij = (true,true) → parallelStep balanced ij = (z2,z2)) := by decide +kernel

theorem timing_change :
    let p : Click := (0,7,false)
    let q : Click := (1,7,false)
    let d : Click := (0,7,true)
    valid balanced [p,q] = true ∧ valid balanced [d,q] = true ∧
    run balanced [p,q] = hub ∧ run balanced [d,q] = (z2,z2) ∧
    ¬ clearPair (localStep balanced p) ∧
    ¬ path (fire (z1,z1)) (z2,z2) 0 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩
  · intro c
    exact (by decide : pendingBit (pulse 3 z1) ≠ false) (c.1 (by unfold high; decide))
  · exact fun h => obstruction (by decide) (by decide) (by decide) (by decide) h (by decide)

end SerialContact

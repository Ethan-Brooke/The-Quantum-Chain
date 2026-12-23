/-
name: APFSEO_On_the_histories_of_safe_crossings_five_bits_tell_whether_a_ring_is_ready_but_if_any_one_bit_may_be_wrong_all_nine_are_needed
title: On the histories of safe crossings five bits tell whether a ring is ready, but if any one bit may be wrong all nine are needed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When does one turn change another?" (Closet apf-seo/time-contact-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. motion_pins: the drive and gates two, three, six and seven.
 2. spoils, fault_pins: with one bit off, on a first turn.
note: That such a fault can come up on the service is not shown. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_StatesReachedSafelyAndStatesOneBitAwayFromAFirstTurn
import Theorems.Thm_APFSEO_With_all_else_fixed_one_more_gate_change_on_the_first_ring_decides_whether_the_end_of_the_second_goes_by_the_order_of_its_own_changes
import Theorems.Thm_APFSEO_With_both_comparisons_built_in_the_contact_crosses_a_ring_only_when_it_is_ready_so_each_such_crossing_is_one_knock_more_and_one_hidden_gate_can_switch_it_on_or_off
import Definitions.Def_APFSEO_TwoTablesOfTrialsByHowFarEachRingHasGone
import Definitions.Def_APFSEO_TheGuardedContactAsARuleAndAsAWire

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

open Blank362 (pick)

theorem motion_pins (T : Finset (Fin 9)) : senses reached T ↔ pins ⊆ T := by
  constructor
  · intro h
    have needPin (i : Fin 9) (x y : St) (j k : ℕ) (a : held x) (b : held y)
        (hj : j ≤ 4) (hk : k ≤ 4)
        (yes : enabled (pulse j x) = true) (no : enabled (pulse k y) ≠ true)
        (eq : ∀ r, r ≠ i → CompletionStudy.bit (pulse j x) r = CompletionStudy.bit (pulse k y) r) :
        i ∈ T := by
      by_contra absent
      have v := launch _ a _ hj
      have w' := launch _ b _ hk
      have o := h _ _ ⟨_,_,v⟩ ⟨_,_,w'⟩ (fun r hr' => eq r (fun e => absent (e ▸ hr')))
      exact no ((criterion w').mp (o.mp ((criterion v).mpr yes)))
    intro i hi
    fin_cases i <;> first | exact absurd hi (by decide) | skip
    · apply needPin 0 z0 z1 4 0 <;> decide
    · apply needPin 3 z2 z2 3 2 <;> decide
    · apply needPin 4 z0 z0 3 2 <;> decide
    · apply needPin 7 z3 z3 4 3 <;> decide
    · apply needPin 8 z1 z1 4 3 <;> decide
  · rintro h a b ⟨u,n,m⟩ ⟨v,k,q⟩ e
    have bitE (i : Fin 9) (hi : i ∈ pins) := e i (h hi)
    have d : a.1 = b.1 := bitE 0 (by decide)
    have f : a.2 2 = b.2 2 := bitE 3 (by decide)
    have g : a.2 3 = b.2 3 := bitE 4 (by decide)
    have l : a.2 6 = b.2 6 := bitE 7 (by decide)
    have r : a.2 7 = b.2 7 := bitE 8 (by decide)
    rw [criterion m,criterion q,enabled,enabled,d,f,g,l,r]

theorem spoils (x : St) (l r : List (Fin 8 → Bool))
    (e : (applyList l (trigger x)).2 = (applyList r (twin (trigger x))).2) :
    ¬receptive x := by
  intro h
  obtain ⟨_,a⟩ := mask_path (trigger x) l
  obtain ⟨_,b⟩ := mask_path (twin (trigger x)) r
  rw [e] at a
  exact (one_read _).mp h.2 _ _ _ a b

/-- The one-bit neighbourhood of the first turn, including its undamaged
    cuts. No reachability of a corrupted value on the paid service is needed. -/
theorem fault_pins (T : Finset (Fin 9)) : senses near T ↔ T = Finset.univ := by
  constructor
  · intro h
    have important (i : Fin 9) (u : St) (k : ℕ) (a : held u) (hk : k ≤ 4)
        (yes : enabled (pulse k u) = true)
        (no : ¬receptive (damage (pulse k u) i)) : i ∈ T := by
      by_contra absent
      have e : ∀ j, j ≠ i →
          CompletionStudy.bit (pulse k u) j = CompletionStudy.bit (damage (pulse k u) i) j := by
        intro j
        cases j using Fin.cases with
        | zero =>
          intro q
          change _ = (if i = 0 then _ else _)
          rw [if_neg (Ne.symm q)]
          rfl
        | succ j =>
          intro q
          change _ = (if i = j.succ then _ else _)
          rw [if_neg (Ne.symm q)]
          rfl
      have r := h _ _ ⟨u,a,k,hk,i,fun _ _ => rfl⟩ ⟨u,a,k,hk,i,e⟩
        (fun j m => e j (fun v => absent (v ▸ m)))
      exact no (r.mp ((criterion (launch _ a _ hk)).mpr yes))
    apply Finset.eq_univ_of_forall
    intro i
    fin_cases i
    · exact important 0 z0 3 (by decide) (by decide) (by decide) (fun p => (by decide : ¬uptake (damage (pulse 3 z0) 0)) p.1)
    · exact important 1 z0 3 (by decide) (by decide) (by decide) (fun p => (by decide : ¬uptake (damage (pulse 3 z0) 1)) p.1)
    · exact important 2 z3 4 (by decide) (by decide) (by decide)
        (spoils _ [pick [0,6],pick [2,4]] [pick [4,7],pick [0,3]] (by decide))
    · exact important 3 z3 4 (by decide) (by decide) (by decide)
        (spoils _ [] [pick [2,3,5],pick [1,2,3,5,7],pick [5,6]] (by decide))
    · exact important 4 z1 4 (by decide) (by decide) (by decide)
        (spoils _ [] [pick [1,2,3],pick [1,2,3,5,6],pick [1,7]] (by decide))
    · exact important 5 z1 4 (by decide) (by decide) (by decide) (fun p => (by decide : ¬uptake (damage (pulse 4 z1) 5)) p.1)
    · exact important 6 z1 4 (by decide) (by decide) (by decide)
        (spoils _ [pick [4,7],pick [0,3]] [pick [0,6],pick [2,4]] (by decide))
    · exact important 7 z1 4 (by decide) (by decide) (by decide) (fun p => (by decide : ¬uptake (damage (pulse 4 z1) 7)) p.1)
    · exact important 8 z0 3 (by decide) (by decide) (by decide) (fun p => (by decide : ¬uptake (damage (pulse 3 z0) 8)) p.1)
  · rintro rfl a b _ _ e
    have g : a = b := Prod.ext (e 0 (Finset.mem_univ _))
      (funext fun i => e i.succ (Finset.mem_univ _))
    rw [g]

end ContactStudy

/-
name: APFSeeker_Two_other_orders_of_the_same_events_do_the_same_and_pass_through_no_state_twice_so_the_way_back_is_not_had_by_going_round_a_loop
title: Two other orders of the same events do the same and pass through no state twice, so the way back is not had by going round a loop
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 363 (Closet seeker/363), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. same_events, simple_run, no_repeat: the two orders.
 2. clean_prefix, clean_paid, clean_control: on the paid service, with the same later words as the first pair.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TwoOrdersInWhichNoStateComesTwice
import Theorems.Thm_APFSeeker_No_one_hold_that_goes_with_the_common_knock_agrees_at_gate_three_with_that_inspection_on_both_a_paid_cut_and_the_same_cut_half_a_turn_on
import Definitions.Def_APFSeeker_WhatTheOutputsShowAtACutAndWhetherAHoldFitsTheInspection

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

theorem same_events :
    (simple false).Perm (simple true) ∧
    ∀ b, (simple b).map (fun i => i == 0) =
      [true,false,true,false,false,false,false,true,false,false,false,false,false] ∧
    ∀ k ∈ simple b, swapG (selectG k) = selectG k := by
  decide

theorem simple_run (z : St) (h : held z) (b : Bool) :
    valid z (simple b) = true ∧ work z (simple b) = 16 ∧
    run (simple b) z = advance b z := by
  rcases OwnMotion.four z h with rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem no_repeat (z : St) (h : held z) (b : Bool) :
    ((simple b).scanl Order363.change z).Nodup := by
  rcases OwnMotion.four z h with rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem clean_prefix (p : paid C hr x w s) (b : Bool) (j : ℕ) :
    let l := ((simple b).map instr).take j
    let t := actW s l
    Executes step (appendW l) s t ∧ charge (appendW l) = ∅ ∧
    Active C hr x (w.append (appendW l)) t ∧ bank t.2 0 = bank s.2 0 ∧
    bank t.2 1 = run ((simple b).take j) (bank s.2 1) := by
  intro l t
  obtain ⟨a,d⟩ := all_prefixes (start_active p) l
  refine ⟨a,suffix_empty _,d,?_⟩
  dsimp only [t,l]
  rw [← List.map_take]
  exact Order363.trace (start_active p) _

theorem clean_paid (p : paid C hr x w s) (b : Bool) :
    paid C hr x (cleanW w b) (cleanEnd s b) ∧
    (cleanEnd s b).1 = s.1 ∧ bank (cleanEnd s b).2 0 = bank s.2 0 ∧
    bank (cleanEnd s b).2 1 = advance b (bank s.2 1) ∧
    view (cleanEnd s b) = rotate b (view s) ∧
    Blank362.sameFutures C x (cleanW w b) (extend w b) := by
  obtain ⟨_,_,q,g,u,f⟩ := performed p b
  have h : held (bank s.2 1) := p.2.2.1.2.2 1
  obtain ⟨a,d⟩ := all_prefixes (start_active p) ((simple b).map instr)
  obtain ⟨e,k⟩ := Order363.trace (start_active p) (simple b)
  rw [(simple_run _ h b).2.2] at k
  have j : paid C hr x (cleanW w b) (cleanEnd s b) := by
    apply (paid_iff d).mpr
    rw [e,k]
    exact ⟨p.2.2.1.2.2 0,(action _ h b).1⟩
  have v : (cleanEnd s b).1 = s.1 := Blank362.grid _ _
  refine ⟨j,v,e,k,?_,Blank362.transfer j q
    (Blank362.bank_agreement j q (v.trans g.symm) (e.trans u.symm) (k.trans f.symm))⟩
  unfold view cleanEnd
  rw [e,k]
  exact represented _ _ h b

theorem clean_control (p : paid C hr x w s) :
    (Blank362.answer C x (cleanW w false) ↔ ¬Blank362.answer C x (cleanW w true)) ∧
    (∀ b, Blank362.sameFutures C x w (cleanW (cleanW w b) (!b))) := by
  constructor
  · have rel (b : Bool) : Blank362.answer C x (cleanW w b) ↔
        Blank362.answer C x (extend w b) := (clean_paid p b).2.2.2.2.2 Blank362.screen
    rw [rel false,rel true]
    exact (distinction p).1
  · intro b
    obtain ⟨q,g,u,f,_⟩ := clean_paid p b
    obtain ⟨r,g',u',f',_⟩ := clean_paid q (!b)
    have h : held (bank s.2 1) := p.2.2.1.2.2 1
    rw [f,(action _ h b).2.2.1] at f'
    apply Blank362.transfer p r
    exact Blank362.bank_agreement p r (g'.trans g).symm (u'.trans u).symm f'.symm

end Order363

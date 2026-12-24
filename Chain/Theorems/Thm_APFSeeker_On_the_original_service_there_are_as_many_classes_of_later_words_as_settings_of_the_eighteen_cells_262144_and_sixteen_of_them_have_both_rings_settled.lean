/-
name: APFSeeker_On_the_original_service_there_are_as_many_classes_of_later_words_as_settings_of_the_eighteen_cells_262144_and_sixteen_of_them_have_both_rings_settled
title: On the original service there are as many classes of later words as settings of the eighteen cells, 262144, and sixteen of them have both rings settled
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 365 (Closet seeker/365), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. forced_bits, set_pair, loads: every setting is reached by one free wire.
 2. distinct, complete: one class for each.
 3. held_codes, counts: the numbers.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_AWireThatSetsAllEighteenCellsAndOneHistoryForEachSetting
import Theorems.Thm_APFSeeker_A_request_that_says_what_the_rings_should_be_next_by_the_whole_history_is_done_by_one_fixed_wire_exactly_when_it_goes_by_the_later_words_that_the_history_allows
import Definitions.Def_APFSeeker_ARequestForTheNextRingsAndAWireThatServesItAtEveryCut

set_option autoImplicit false

namespace Balance365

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

open Seeker.Prediction312 (respects)

open Seeker.Families090 (cellTest90 cellTestKeys90 cellTestRuns90)

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

theorem forced_bits (p : Active C hr x w s) (r : St × St) :
    bits (put s (constant r)).2 = pack r := by
  funext j
  have h := gate_values (constant r) s.2 j
  rw [p.2,if_pos rfl] at h
  refine h.trans ?_
  change WireCheck.see s.2 (if pack r j then .cross .blank else .blank) = pack r j
  cases pack r j <;> rfl

theorem set_pair (p : Active C hr x w s) (r : St × St) :
    OnGrid C hr x s (pass w (constant r)) (put s (constant r)) ∧
    charge (wireAt (gate (constant r))) = ∅ ∧ pair (put s (constant r)) = r ∧
    (paid C hr x (pass w (constant r)) (put s (constant r)) ↔ held r.1 ∧ held r.2) := by
  have q : Active C hr x (pass w (constant r)) (put s (constant r)) := one_active p (constant r)
  have e : pair (put s (constant r)) = r := by
    rw [← unpack_pair, forced_bits p r, unpack_pack]
  refine ⟨⟨q,rfl⟩,empty_alone _,e,?_⟩
  rw [paid_iff q]
  change (held (pair (put s (constant r))).1 ∧ held (pair (put s (constant r))).2) ↔ _
  rw [e]

theorem loads (C : NNReal) (hc : 1 ≤ C) (b : Bool) (r : St × St) :
    OnGrid C (respects hc) (start site b named83) (afterService89 named83) (rep r) (out r) ∧
    charge (wireAt (gate (constant r))) = ∅ ∧ pair (out r) = r ∧
    (paid C (respects hc) (start site b named83) (rep r) (out r) ↔ held r.1 ∧ held r.2) := by
  exact set_pair (start_active (named_start C hc b)) r

theorem distinct (C : NNReal) (hc : 1 ≤ C) (b : Bool) (a d : St × St) :
    Future C (start site b named83) (rep a) (start site b named83) (rep d) ↔ a = d := by
  obtain ⟨p,_,i,_⟩ := loads C hc b a
  obtain ⟨q,_,j,_⟩ := loads C hc b d
  rw [profile_iff p.1 q.1 (p.2.trans q.2.symm),i,j]

theorem complete (hc : 1 ≤ C) (b : Bool)
    (p : OnGrid C (respects hc) (start site b named83) (afterService89 named83) w s) :
    ∃! r : St × St, Future C (start site b named83) w (start site b named83) (rep r) := by
  have eq (r : St × St) : Future C (start site b named83) w (start site b named83) (rep r) ↔
      pair s = r := by
    obtain ⟨q,_,e,_⟩ := loads C hc b r
    rw [profile_iff p.1 q.1 (p.2.trans q.2.symm),e]
  exact ⟨pair s,(eq _).mpr rfl,fun r h => ((eq r).mp h).symm⟩

theorem held_codes (r : St × St) :
    (held r.1 ∧ held r.2) ↔ ∃! i, heldPair i = r := by
  have ok : ∀ i : Fin 4, held (phase i) := by decide
  have inj : ∀ i j : Fin 4, phase i = phase j → i = j := by decide
  have code (a : St) (h : held a) : ∃ i, phase i = a := by
    rcases OwnMotion.four a h with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨i,f⟩ := code _ a
    obtain ⟨j,g⟩ := code _ b
    refine ⟨(i,j),Prod.ext f g,?_⟩
    intro z h
    exact Prod.ext (inj _ _ ((congrArg Prod.fst h).trans f.symm))
      (inj _ _ ((congrArg Prod.snd h).trans g.symm))
  · rintro ⟨i,rfl,_⟩
    exact ⟨ok _,ok _⟩

theorem counts :
    Fintype.card (St × St) = 262144 ∧ Fintype.card (Fin 4 × Fin 4) = 16 := by
  change Fintype.card ((Bool × (Fin 8 → Bool)) × (Bool × (Fin 8 → Bool))) = _ ∧ _
  simp

end Balance365

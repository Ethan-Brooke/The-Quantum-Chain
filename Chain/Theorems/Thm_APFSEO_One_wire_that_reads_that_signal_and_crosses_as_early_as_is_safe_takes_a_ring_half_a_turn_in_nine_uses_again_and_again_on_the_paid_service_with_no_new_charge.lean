/-
name: APFSEO_One_wire_that_reads_that_signal_and_crosses_as_early_as_is_safe_takes_a_ring_half_a_turn_in_nine_uses_again_and_again_on_the_paid_service_with_no_new_charge
title: One wire that reads that signal and crosses as early as is safe takes a ring half a turn in nine uses, again and again, on the paid service with no new charge
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. sense_ok, autoWire_reads, runs: the wire.
 2. auto_history, nine, pairs: crossings at the first and fifth use, settled at the ninth.
 3. repeated_on_service: at the whole bill.
note: From the starts where the input is drawn. On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AWireThatCrossesAsSoonAsTheSignalAllows
import Theorems.Thm_APFSEO_On_those_histories_five_bits_of_the_present_ring_tell_exactly_when_the_next_crossing_is_safe_and_no_smaller_set_of_bits_does
import Definitions.Def_APFSEO_TheSignalMadeOfTheInputAndFourGates

set_option autoImplicit false

namespace CausalOrder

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

open APFMark.Inside (runWire thenWire)

open APFMark.Wired (one_wire_after_another_is_a_wire)

open WireCheck (G Mem Wire2 see mux branch)

open ReentryStudy (gate lit)

theorem sense_ok (z : Mem) (i : Fin 2) : see z (sense i) = enabled (bank z i) := by
  unfold sense
  dsimp only
  rw [WireCheck.mux,WireCheck.mux,WireCheck.mux,WireCheck.mux,WireCheck.mux]
  fin_cases i
  · change see z (if enabled (bank z 0) then .cross .blank else .blank) = enabled (bank z 0)
    cases enabled (bank z 0) <;> rfl
  · change see z (if enabled (bank z 1) then .cross .blank else .blank) = enabled (bank z 1)
    cases enabled (bank z 1) <;> rfl

theorem autoWire_reads (z : Mem) (i j : Fin 2) :
    bank (runWire G.dims (autoWire i) z) j =
      if i = j then move (enabled (bank z i)) (bank z j) else bank z j := by
  let f := if enabled (bank z i) then feedbackAt i else refreshAt i
  have val (k : Fin (G.dims.2+1)) :
      value ((runWire G.dims (autoWire i) z).2 k) = value ((runWire G.dims f z).2 k) := by
    change see z (branch (sense i) fun b => if b then (feedbackAt i).2 k else (refreshAt i).2 k) = _
    rw [WireCheck.mux,sense_ok]
    unfold f
    split <;> rfl
  have eq : bank (runWire G.dims (autoWire i) z) j = bank (runWire G.dims f z) j := by
    fin_cases j <;> apply Prod.ext
    · exact val 0
    · exact funext fun _ => val _
    · exact val 9
    · exact funext fun _ => val _
  rw [eq]
  unfold f
  cases enabled (bank z i)
  · exact refresh_reads _ _ _
  · exact feedback_reads _ _ _

theorem runs (p : paid C hr x w s) (n : ℕ) :
    let t := actW s (List.replicate n (autoWire 1))
    bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = advanceOne^[n] (bank s.2 1) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    let t := actW s (List.replicate n (autoWire 1))
    have a := (all_prefixes (start_active p) (List.replicate n (autoWire 1))).2.2
    rw [List.replicate_add]
    simp only [actW,List.foldl_append,List.replicate_one,List.foldl_cons,List.foldl_nil]
    change bank (runWire G.dims (gate (autoWire 1)) t.2) 0 = _ ∧
      bank (runWire G.dims (gate (autoWire 1)) t.2) 1 = _
    rw [guarded_reads _ _ a,guarded_reads _ _ a,autoWire_reads,autoWire_reads,
      Function.iterate_succ_apply']
    exact ⟨ih.1,congrArg advanceOne ih.2⟩

theorem auto_history (x : St) (a : held x) (n : ℕ) :
    ∃ c p, History x c p (advanceOne^[n] x) := by
  induction n with
  | zero => exact ⟨_,_,History.start a⟩
  | succ n ih =>
    obtain ⟨c,p,h⟩ := ih
    rw [Function.iterate_succ_apply',advanceOne]
    by_cases e : enabled (advanceOne^[n] x) = true
    · rw [e]
      exact ⟨_,_,local_cross h e⟩
    · have a : ¬ held (advanceOne^[n] x) := by
        intro b
        apply e
        generalize advanceOne^[n] x = v at b ⊢
        rcases OwnMotion.four v b with rfl|rfl|rfl|rfl <;> decide
      rw [Bool.eq_false_iff.mpr e]
      exact ⟨_,_,History.gate (x := advanceOne^[n] x) h ⟨a, fun _ => Or.inr rfl⟩⟩

theorem nine (z : St) (a : held z) (d : z.1 = true) :
    advanceOne^[9] z = knock (knock z) ∧
    (∀ i : Fin 9, enabled (advanceOne^[i.val] z) = true ↔ i.val = 0 ∨ i.val = 4) ∧
    (∀ i : Fin 9, held (advanceOne^[i.val] z) ↔ i.val = 0) := by
  rcases OwnMotion.four z a with rfl|rfl|rfl|rfl <;> first | contradiction | decide +kernel

theorem pairs (z : St) (a : held z) (d : z.1 = true) (m : ℕ) :
    advanceOne^[9*m] z = knock^[2*m] z ∧ held (knock^[2*m] z) ∧ (knock^[2*m] z).1 = true := by
  induction m with
  | zero => exact ⟨rfl,a,d⟩
  | succ m ih =>
    obtain ⟨e,b,g⟩ := ih
    have u := (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ b).1
    have v := (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ u).1
    rw [show 9*(m+1) = 9+9*m by omega,show 2*(m+1) = 2+2*m by omega,
      Function.iterate_add_apply,Function.iterate_add_apply,e,(nine _ b g).1]
    exact ⟨rfl,v,(Bool.not_not _).trans g⟩

theorem repeated_on_service (p : paid C hr x w s) (d : (bank s.2 1).1 = true) (m : ℕ) :
    let l := List.replicate (9*m) (autoWire 1)
    let t := actW s l
    Executes step (appendW l) s t ∧ charge (appendW l) = ∅ ∧
    paid C hr x (w.append (appendW l)) t ∧
    bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = knock^[2*m] (bank s.2 1) := by
  have a := pairs (bank s.2 1) (p.2.2.1.2.2 1) d m
  obtain ⟨u,v⟩ := runs p (9*m)
  rw [a.1] at v
  obtain ⟨r,f⟩ := all_prefixes (start_active p) (List.replicate (9*m) (autoWire 1))
  refine ⟨r,suffix_empty _,(paid_iff f).mpr ?_,u,v⟩
  rw [u,v]
  exact ⟨p.2.2.1.2.2 0,a.2.1⟩

end CausalOrder

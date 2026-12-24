/-
name: APFSib_On_rings_drawn_in_marks_the_original_knock_feeds_one_output_into_the_other_two_knocks_bring_none_back_and_a_list_told_by_itself_has_both_outputs_of_every_ring_it_touches
title: On rings drawn in marks the original knock feeds one output into the other, two knocks bring none back, and a list told by itself has both outputs of every ring it touches
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the case tied together (Closet sib/Research/The_case_tied_together_2026-12-23), 23 December 2026, 18:35. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 the_raw_step_feeds_one_output_into_the_other, two_knocks_bring_no_output_back, every_reading_is_met, a_list_told_by_itself_has_both, a_context_of_raw_outputs_told_by_itself_is_held_rings.
note: That any other context is such a list is not shown. Call 8 and records 165 and 193 stay in the count (Auditor 309). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheOutputsOfRingsDrawnInMarksAndTheirKnockAndAListOfOutputsToldByItself
import Theorems.Thm_APFSib_If_no_reading_but_a_plain_number_stands_still_through_every_hold_of_a_list_of_outputs_then_its_common_knock_does_nothing_or_turns_all_over_or_is_the_knock_of_held_rings
import Definitions.Def_APFSib_ARearrangementOfAListOfOutputsAHoldThatGoesWithAKnockAndWhatNoHoldChanges

set_option autoImplicit false

namespace APFSib.RawStep

open APFBuilder.OccupantRebuilt APFSib.MobiusOccupant.ContextHoldReach APFSib.RingsFromTheKnock

variable {N : ℕ}

/-- **1. The raw step feeds one output into the other.** After the original knock, what stands at each output is what stood at the
OTHER output of its ring, turned over at mark 3 and as it was at mark 7. That is the common knock. -/
theorem the_raw_step_feeds_one_output_into_the_other (z : Fin N → MarkRing) :
    outs (knocked z) = cknock (outs z) ∧ ∀ (r : Fin N) (b : Bool), outs (knocked z) (r, b) = xor (outs z (r, !b)) (!b) :=
  ⟨funext fun p => by simp [outs, knocked, outR_knock, cknock], fun r b => by simp [outs, knocked, outR_knock]⟩

/-- **2. Two knocks turn every output over,** so they bring none back. -/
theorem two_knocks_bring_no_output_back (z : Fin N → MarkRing) (p : Fin N × Bool) : outs (knocked (knocked z)) p = !(outs z p) := by
  obtain ⟨r, b⟩ := p
  rw [(the_raw_step_feeds_one_output_into_the_other _).2, (the_raw_step_feeds_one_output_into_the_other _).2]
  cases b <;> simp

theorem every_reading_is_met (o : Outs N) : ∃ z : Fin N → MarkRing, outs z = o := by
  choose z h0 h1 using fun r => every_two_outputs_are_met (o (r, false)) (o (r, true))
  refine ⟨z, funext fun p => ?_⟩
  obtain ⟨r, b⟩ := p
  cases b
  · exact h0 r
  · exact h1 r

/-- **3. A list of raw outputs that is told by itself has both outputs of every ring it touches.** No holds are spoken of. -/
theorem a_list_told_by_itself_has_both (L : Set (Fin N × Bool)) : ToldByItself L ↔ ∀ r b, (r, b) ∈ L → (r, !b) ∈ L := by
  classical
  constructor
  · intro h r b hb
    by_contra hn
    obtain ⟨z, hz⟩ := every_reading_is_met (N := N) fun _ => false
    obtain ⟨z', hz'⟩ := every_reading_is_met (N := N) fun p => decide (p = (r, !b))
    have := h z z' (fun p hp => by
      rw [hz, hz']
      have : p ≠ (r, !b) := fun e => hn (e ▸ hp)
      simp [this]) (r, b) hb
    rw [(the_raw_step_feeds_one_output_into_the_other z).2, (the_raw_step_feeds_one_output_into_the_other z').2, hz, hz'] at this
    simp at this
  · rintro h z z' hz ⟨r, b⟩ hp
    rw [(the_raw_step_feeds_one_output_into_the_other z).2, (the_raw_step_feeds_one_output_into_the_other z').2, hz _ (h r b hp)]

/-- **4. So it is held rings.** Whatever raw outputs a context lists, if what it reads next is told by what it reads now, the list falls in
pairs on which the original knock is the common knock of that many rings. -/
theorem a_context_of_raw_outputs_told_by_itself_is_held_rings (L : Set (Fin N × Bool)) (h : ToldByItself L) :
    ∃ (n : ℕ) (e : L ≃ Fin n × Bool), ∀ (z : Fin N → MarkRing) (o : Outs n), (∀ p : L, outs z p = o (e p)) →
      ∀ p : L, outs (knocked z) p = cknock o (e p) := by
  classical
  have hb := (a_list_told_by_itself_has_both L).1 h
  let π : Equiv.Perm L := ⟨fun p => ⟨(p.1.1, !p.1.2), hb _ _ p.2⟩, fun p => ⟨(p.1.1, !p.1.2), hb _ _ p.2⟩,
    fun p => by simp, fun p => by simp⟩
  let s : L → Bool := fun p => !p.1.2
  have ht : TwiceIsOver π s := fun o p => by
    have : π (π p) = p := by simp [π]
    simp only [turn, this]
    simp only [π, s, Equiv.coe_fn_mk]
    cases o p <;> cases p.1.2 <;> rfl
  obtain ⟨n, e, he⟩ := a_knock_whose_double_turns_all_over_makes_rings π s ht
  refine ⟨n, e, fun z o ho p => ?_⟩
  have h1 := congrFun (he o) p
  simp only [Function.comp] at h1
  rw [← h1, (show outs (knocked z) p.1 = _ from (the_raw_step_feeds_one_output_into_the_other z).2 p.1.1 p.1.2)]
  have h2 := ho (π p)
  simp only [turn, Function.comp]
  rw [← h2]; rfl

end APFSib.RawStep

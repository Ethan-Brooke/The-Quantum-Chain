/-
name: APFSeeker_in_a_context_of_three_ring_places_the_second_ring_is_copied_to_the_third_and_the_copy_is_turned_over_just_when_the_firsts_mark_is_drawn_both_rings_left_as_they_were
title: In a context of three ring places, the second ring is copied to the third, and the copy is turned over just when the first's mark is drawn, both rings left as they were
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker (354), Closet branch seeker/354-intake-20261221, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The copy writes the whole second ring over the third place, and the turn then acts on the copy. Both first rings are left as they
    were at each step, form by form.
 2. For a held second ring the third place then holds it, turned over exactly when the first ring's mark at 3 is drawn.
 3. Both are steps of the mark grammar. The copy keeps the third place's record and no other, and the turn keeps none.
 4. The context of two modulators lists two places only.
note: A larger context than B06's original receiver, which has two places. Not shown: that the copy joins the first ring's crossing list, that it can be done again without writing over the earlier answer, or a price on B06. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_AContextOfThreeRingPlacesTheCopyOfTheSecondRingAndItsTurnByTheFirstsMark
import Theorems.Thm_APFBuilder_one_wire_of_the_original_two_modulator_context_turns_the_second_ring_over_just_when_the_firsts_mark_is_drawn_and_keeps_no_record
import Definitions.Def_APFBuilder_TheWireByWhichTheFirstsMarkTurnsTheSecondRingOverAndOneMomentOfTheTwo

set_option autoImplicit false

namespace Seeker.Third354

open LawsOfForm APFMark.Inside

open APFPaper5.K1.SideAndRing (held knock)

open Builder.TurnsOver602 (turnedOver)

open APFMark.Words (Fr step keptFrag)

theorem copies (s : State) :
    sources (copied s) = sources s ∧ third (copied s) = secondOf (sources s) := by
  constructor <;> apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

theorem acts (s : State) :
    sources (finish s) = sources s ∧
    third (finish s) = secondOf (turnedOver (sources s)) := by
  constructor <;> apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

theorem placed (s : State) (h : held (readsCell (secondOf (sources s)))) :
    step three three (.wire three copy) s (copied s) ∧
    step three three (.wire three turn) (copied s) (finish s) ∧
    sources (copied s) = sources s ∧ sources (finish s) = sources s ∧
    readsCell (third (finish s)) =
      if (readsCell (firstOf (sources s))).2 3 then
        knock (knock (readsCell (secondOf (sources s)))) else readsCell (secondOf (sources s)) := by
  refine ⟨⟨trivial, rfl⟩, ⟨trivial, rfl⟩, (copies s).1, (acts s).1, ?_⟩
  rw [(acts s).2]
  exact Builder.TurnsOver602.the_second_is_turned_over_just_when_the_firsts_mark_is_drawn _ h

theorem kept :
    keptFrag three three three (.wire three copy) = {2} ∧
    keptFrag three three three (.wire three turn) = ∅ := by
  classical
  have h (w : Wire three.dims) (i : Fin (three.dims.1 + 1)) :
      i ∈ keptFrag three three three (.wire three w) ↔
      ∃ s : State, sideAt three.dims three.content i (runWire three.dims w s) ≠
        sideAt three.dims three.content i s := by
    simp only [keptFrag, Finset.mem_filter, Finset.mem_univ, true_and, canChangeSide,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, z⟩ => z, fun z => ⟨i.isLt, z⟩⟩
  constructor
  · ext i
    rw [h, Finset.mem_singleton]
    fin_cases i
    · exact ⟨fun ⟨_, e⟩ => (e rfl).elim, fun x => by cases x⟩
    · exact ⟨fun ⟨_, e⟩ => (e rfl).elim, fun x => by cases x⟩
    · exact ⟨fun _ => rfl, fun _ => ⟨(fun _ => Form.blank,
        fun j => if j.val = 18 then marked else Form.blank), by decide⟩⟩
  · ext i
    rw [h]
    simp only [Finset.notMem_empty]
    fin_cases i <;> exact iff_false_intro (fun ⟨_, e⟩ => e rfl)

theorem two_has_no_spare (i : Fin (twoModulators.dims.1 + 1)) : i = 0 ∨ i = 1 := by
  fin_cases i <;> decide

end Seeker.Third354

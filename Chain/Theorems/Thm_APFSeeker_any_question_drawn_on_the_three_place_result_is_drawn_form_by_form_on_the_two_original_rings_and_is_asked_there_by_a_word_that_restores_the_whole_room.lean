/-
name: APFSeeker_any_question_drawn_on_the_three_place_result_is_drawn_form_by_form_on_the_two_original_rings_and_is_asked_there_by_a_word_that_restores_the_whole_room
title: Any question drawn on the three-place result is drawn, form by form, on the two original rings, and is asked there by a word that restores the whole room
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker (355), Closet branch seeker/355-two-place-receiver-20261221, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Take the third ring place of the row named for the copy and its turning over. Any expression drawn there is the same raw form as
    one expression drawn on the two original rings, whatever the third place held before.
 2. The word that asks it draws the question in the first listed cell, reads it, and draws that cell's own form back. It runs exactly
    when the answer is the one asked for, and it ends in the very room it began in.
 3. All its records are among the three original keys.
note: The room of B06 has two ring places, and no third is added. The question is asked for one answer at a time: if the answer is the other, the word does not run, and nothing is recorded. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheQuestionsOfTheThreePlaceResultDrawnOnTheTwoOriginalRings
import Theorems.Thm_APFSeeker_in_a_context_of_three_ring_places_the_second_ring_is_copied_to_the_third_and_the_copy_is_turned_over_just_when_the_firsts_mark_is_drawn_both_rings_left_as_they_were
import Definitions.Def_APFSeeker_AContextOfThreeRingPlacesTheCopyOfTheSecondRingAndItsTurnByTheFirstsMark

set_option autoImplicit false

namespace Seeker.Query355

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (twoModulators drawCell secondOf)

open Third354 (three sources finish)

open Dispatch (Room keys)

open Contact (Memory)

open OccupiedFlight (charge)

open Tap150 (post postWire readZero postAction withZero)

theorem padded (m : Memory) : sources (pad m) = m := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

theorem coordinate (z : Third354.State) (n : Nat) :
    drawCell twoModulators.dims (sources z) (slot n) =
      drawCell three.dims (finish z) (.var n) := by
  by_cases h : n < 30
  · have hfin (i : Fin 30) : drawCell twoModulators.dims (sources z) (slot i.val) =
        drawCell three.dims (finish z) (.var i.val) := by
      fin_cases i <;> rfl
    exact hfin ⟨n,h⟩
  · have a : ¬ n < 2 := by omega
    have b : n ≠ 2 := by omega
    have c : ¬ n < 21 := by omega
    have d : ¬ n < three.dims.1 + 1 := by change ¬ n < 3; omega
    have f : ¬ n - (three.dims.1 + 1) < three.dims.2 + 1 := by change ¬ n - 3 < 27; omega
    rw [slot, if_neg a, if_neg b, if_neg c, dif_neg h, drawCell, drawCell, dif_neg d, dif_neg f]

/-- Exact equality of the resulting raw form for every expression. -/
theorem exactForm (z : Third354.State) (e : Expr) :
    drawCell twoModulators.dims (sources z) (pull e) =
      drawCell three.dims (finish z) e := by
  induction e with
  | blank => rfl
  | var n => exact coordinate z n
  | cross _ ih => rw [pull, drawCell, drawCell, ih]
  | beside _ _ ih jh => rw [pull, drawCell, drawCell, ih, jh]

theorem fromAny (z : Third354.State) (e : Expr) :
    result (sources z) e = drawCell three.dims (finish z) e := exactForm z e

/-- The intermediate contact touches just listed zero. Both interiors,
the other listed cell, grid and book are preserved. -/
theorem exposure (s : Room) (e : Expr) :
    act (post (ask e true)) s = withZero (result s.2 e) s := postAction _ _

theorem run (a : Form) (e : Expr) (b : Bool) (s t : Room) (hs : s.2.1 0 = a) :
    Executes step (probe a e b) s t ↔ value (result s.2 e) = b ∧ t = s := by
  let u := withZero (drawCell twoModulators.dims s.2 (ask e b)) s
  have postEq : act (post (ask e b)) s = u := postAction _ _
  have guard : runs readZero u ↔ value (result s.2 e) = b := by
    change value (drawCell twoModulators.dims s.2 (ask e b)) = true ↔ _
    cases b
    · change (!(value (result s.2 e))) = true ↔ _
      cases value (result s.2 e) <;> decide
    · rfl
  have restore : act (post (embed a)) u = s := by
    rw [postAction, APFMark.Inside.an_arrangement_written_as_an_expression_is_drawn_as_itself]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    fin_cases i
    · exact hs.symm
    · rfl
  constructor
  · rintro ⟨m,⟨_,hm⟩,n,⟨hr,hn⟩,v,⟨_,hv⟩,ht⟩
    rw [postEq] at hm
    subst m
    change n = u at hn
    subst n
    rw [restore] at hv
    change v = t at ht
    exact ⟨guard.mp hr,ht.symm.trans hv⟩
  · rintro ⟨hr,ht⟩
    subst t
    exact ⟨u,⟨trivial,postEq.symm⟩,u,⟨guard.mpr hr,rfl⟩,s,⟨trivial,restore.symm⟩,rfl⟩

theorem cost (a : Form) (e : Expr) (b : Bool) : charge (probe a e b) ⊆ keys := by
  have h0 : keptFrag gTwo gTwo gTwo readZero = ∅ := Finset.map_empty _
  change keptFrag gTwo gTwo gTwo (post (ask e b)) ∪
    (keptFrag gTwo gTwo gTwo readZero ∪ (keptFrag gTwo gTwo gTwo (post (embed a)) ∪ ∅)) ⊆ keys
  rw [h0, Finset.empty_union, Finset.union_empty, Finset.union_subset_iff]
  exact ⟨Dispatch.wireCost _,Dispatch.wireCost _⟩

end Seeker.Query355

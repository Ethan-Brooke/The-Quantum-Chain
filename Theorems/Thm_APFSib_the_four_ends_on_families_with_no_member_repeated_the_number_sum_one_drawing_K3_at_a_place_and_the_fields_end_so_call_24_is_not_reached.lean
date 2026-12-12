/-
APF Foundation Ledger — theorem node (Sib, atom pass 6, 2026-12-11; not gated, not reviewed)
name: APFSib_the_four_ends_on_families_with_no_member_repeated_the_number_sum_one_drawing_K3_at_a_place_and_the_fields_end_so_call_24_is_not_reached
title: The four ends on families with no member repeated: the number sum, one drawing, K3 at a place and the field's
 end; so call 24 is not reached
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 15:20 ("1,2b,3b"), choosing call 2 (b) of Sib's TEE-UP of 15:20. BASIS 49:
 call 24 is reached at four ends, row 809's statements 9, 6, 7 and 11, each only through FamilyN, a list, which allows
 a context to be repeated. Auditor 077: "If only a formal family is consumed, state that narrower result." BASIS 44
 section 3: an item can leave by the ends restated so that they do not use it. Built on this packet's definitions,
 the master's context of any number of held rings and its lemmas (numN_add, numN_zero, the knocked context, the
 knocked tally's number, one number exactly when one oriented multiplicity), and row 809 for the bridge only.
status: PROVED (standard axioms).
statement: in words. Of families of contexts of n held rings with no member repeated.
 1. (The number sum.) A family's number is its members' sum.
 2. (One drawing, in the sentence's scope.) If objects every record reads alike are one, and a record of a family in
    scope reads it only through the oriented multiplicity of its drawing, then two families in scope with one
    drawing are one object.
 3. (K3 at a place, in scope.) The same, for two families in scope whose drawings have one number.
 4. (The field's end.) Under call 8's held rings (h8) and record 107's family at a point (h107), knocking every
    member of a place's family turns its drawing's number by i on every ring.
 5. (The bridge, nothing lost.) A family with no member repeated has, as its drawing, row 809's drawing of its list
    of members. So on such families 1 to 4 say what row 809's statements 9, 6, 7 and 11 say.
note: What it does to call 24. Statements 1 to 4 are stated and proved on finite sets of contexts; none reaches
 FamilyN, tallyN or row 809's list operations (checks/reach_atom_pass_6.out walks each statement's type and proof;
 statement 5 is the control that does). With them in the places of row 809's statements 9, 6, 7 and 11, call 24 is
 not reached. The cost, which the author chose: the four ends no longer speak of a place that holds a context more
 than once. They say nothing about such a place; they do not say it cannot exist. If a later end needs multiplicity
 at a place, call 24 comes back as that end's premise. The premises the ends keep: hrec (the installed sentence,
 scoped), hB01 (B01 and call 7), the scope condition, h8 (call 8) and h107 (record 107). No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AFamilyOfContextsAtAPointWithNoMemberRepeatedItsDrawingAndItsDrawingWithEveryMemberKnocked
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two
import Theorems.Thm_APFSib_a_familys_tally_is_the_drawing_of_its_ways_listed_side_by_side_so_19_November_09_43_is_the_installed_sentence_typed_as_its_runs_half_is_and_the_ends_need_no_tally

set_option autoImplicit false

namespace APFSib.NoRepeats

open APFOccupant.AnyRings APFOriented APFPaper5.K1.SideAndRing

variable {n : ℕ}

/-- **1. The number sum:** a family's number is its members' sum. The number is additive (`numN_add`), so it is
summed member by member. -/
theorem a_familys_number_is_its_members_sum (F : SetFamily n) :
    numN (setDrawing F) = ∑ c ∈ F, numN (waysN c) :=
  map_sum (AddMonoidHom.mk' numN numN_add) waysN F

/-- **2. One drawing, in the sentence's scope:** two families in scope with one drawing are one object. -/
theorem families_with_one_drawing_are_one_in_the_sentences_scope {O ι : Type*}
    (keepsNoMemberRecord : SetFamily n → Prop) (obj : SetFamily n → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hrec : ∀ k F F', keepsNoMemberRecord F → keepsNoMemberRecord F' →
      omult oppN (setDrawing F) = omult oppN (setDrawing F') → ρ k (obj F) = ρ k (obj F'))
    (F F' : SetFamily n) (hf : keepsNoMemberRecord F) (hf' : keepsNoMemberRecord F')
    (h : setDrawing F = setDrawing F') : obj F = obj F' :=
  hB01 _ _ fun k => hrec k F F' hf hf' (by rw [h])

/-- **3. K3 at a place, in the sentence's scope:** two families in scope whose drawings have one number are one
object. -/
theorem k3s_end_at_a_place_in_the_sentences_scope {O ι : Type*}
    (keepsNoMemberRecord : SetFamily n → Prop) (obj : SetFamily n → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hrec : ∀ k F F', keepsNoMemberRecord F → keepsNoMemberRecord F' →
      omult oppN (setDrawing F) = omult oppN (setDrawing F') → ρ k (obj F) = ρ k (obj F'))
    (F F' : SetFamily n) (hf : keepsNoMemberRecord F) (hf' : keepsNoMemberRecord F')
    (h : numN (setDrawing F) = numN (setDrawing F')) : obj F = obj F' :=
  hB01 _ _ fun k => hrec k F F' hf hf' ((one_number_exactly_when_one_oriented_multiplicity _ _).1 h)

/-- With every member's rings held, the family with every member knocked has its drawing knocked. Knocking a
drawing is additive (it only moves each value from one way to another), so it is done member by member. -/
theorem every_member_knocked_knocks_the_drawing (F : SetFamily n) (hs : ∀ c ∈ F, ∀ k, held (c k)) :
    setDrawingKnocked F = knockedN (setDrawing F) := by
  show ∑ c ∈ F, waysN (knockCtx c) = knockedN (∑ c ∈ F, waysN c)
  rw [show knockedN (∑ c ∈ F, waysN c) = ∑ c ∈ F, knockedN (waysN c) from
    map_sum (AddMonoidHom.mk' knockedN fun _ _ => rfl) waysN F]
  exact Finset.sum_congr rfl fun c hc => a_context_of_held_rings_knocked_holds_its_ways_knocked c (hs c hc)

/-- **4. The field's end:** under call 8's held rings and record 107's family at a point, knocking every member of a
place's family turns its drawing's number by `i` on every ring. -/
theorem the_fields_end_under_call_8_and_record_107 {Pt : Type*} (IsCtx : CtxN n → Prop)
    (h8 : ∀ c, IsCtx c → ∀ k, held (c k)) (FF : Pt → SetFamily n) (h107 : ∀ p, ∀ c ∈ FF p, IsCtx c) :
    ∀ p, numN (setDrawingKnocked (FF p)) = fun k => ⟨0, 1⟩ * numN (setDrawing (FF p)) k := by
  intro p
  rw [every_member_knocked_knocks_the_drawing (FF p) fun c hc k => h8 c (h107 p c hc) k,
    a_knocked_tallys_number_is_i_times]

/-- **5. The bridge, nothing lost:** a family with no member repeated has, as its drawing, row 809's drawing of its
list of members. -/
theorem the_drawing_is_row_809s_drawing_of_its_list (F : SetFamily n) :
    setDrawing F = APFSib.FamilyDrawing.familyDrawing F.toList := by
  rw [APFSib.FamilyDrawing.the_drawing_of_a_familys_ways_is_its_tally, tallyN, setDrawing,
    Finset.sum_map_toList]

end APFSib.NoRepeats

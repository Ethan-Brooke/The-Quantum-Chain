/-
APF Foundation Ledger — theorem node (Sib, atom pass 1, 2026-12-11; not gated, not reviewed)
name: APFSib_a_familys_tally_is_the_drawing_of_its_ways_listed_side_by_side_so_19_November_09_43_is_the_installed_sentence_typed_as_its_runs_half_is_and_the_ends_need_no_tally
title: A family's tally is the drawing of its ways listed side by side; so 19 November 09:43 is the installed
 sentence typed as its runs half is, and the ends at one tally and at K3 need no tally
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentence quoted below is read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 13:01 ("get after it"), after the atom ledger (MSG sib 364): derive atom AT27
 (a family's record-reading is its tally, 19 November 09:43) from AT23 (marks of one kind drawn side by side add).
 Auditor 029 (BASIS 44 section 2): in row 560, hone and hadd are assumed of the reading T, not derived from the
 installed sentence, and hadd ranges over every pair of lists while the sentence is scoped. BASIS 44 section 3 names
 the way out: the singleton calibration and side-by-side addition bound from source, or the ends restated not to use
 the identification. Built on this packet's definitions, the master's row 560 (the tally is the one side-by-side
 reading) and row 562 (the ends at one tally and at K3 in the sentence's scope).
status: PROVED (standard axioms).
statement: in words. Of contexts of n held rings and families of them.
 1. (Runs.) Row 517's drawing of a run of hops is the drawing of its list: the sentence's runs half is typed by
    listDrawing.
 2. (A member.) The drawing of a context's listed ways is its ways (waysN): each ring lists its one way once.
 3. (Side by side.) The drawing of two lists side by side is the sum of their drawings; so families drawn side by
    side add, and nothing drawn draws nothing.
 4. (The identification.) The drawing of a family's ways is its tally: familyDrawing = tallyN.
 5. (Row 560's premises.) The drawing meets row 560's hone and hadd as theorems, so row 560's statement 6 gives 4
    again.
 6. (The end at one tally, with no tally.) If objects every record reads alike are one, and a record of a family in
    scope reads it only through the oriented multiplicity of the drawing of its ways, then two families in scope
    whose ways have one drawing are one object.
 7. (K3 at a place, with no tally.) The same, for two families in scope whose ways' drawings have one number.
 8. (Nothing is lost.) 6 and 7 are row 562's statements 1 and 2: with the record premise said of the drawing, they
    give row 562's conclusions, and row 562's record premise is the one in 6 and 7.
 9. (A family's number.) A family's number is its members' sum, said of the drawing of its ways, proved with no
    tally.
 10. (Knocked.) A family of contexts of held rings, all knocked, has its drawing knocked; proved with no tally.
 11. (The field's end, on the drawing.) Under call 8's held rings (h8) and record 107's family at a point (h107),
    knocking a place's family turns its drawing's number by i on every ring. This is row 561's field end with the
    drawing in the tally's place, proved with no tally.
note: What it does to 09:43. Auditor 029's two points are met as follows. hone is no assumption: a one-member family's
 drawing is the member's ways because each ring lists its one way once (2). hadd is no assumption over pairs of
 families: the drawing of a list counts each mark, and a count of two lists side by side is their sum, of every list
 (3); the ends read each family through its own drawing, family by family, inside the sentence's scope (6, 7). What
 remains is one typing, for the Auditor: that "the family's ways" are its members' ways listed side by side and read
 by how often each is drawn. It is the typing the sentence's runs half already has (1; row 517's runDrawing, under
 which calls 3 and 4 left), and the sentence says of both halves "marks of one kind drawn side by side add" and
 "not said of the calculus, where a call made again is the call", which is 09:43's "a count counts repeats". If the
 Auditor takes the typing, tallyN is a name for familyDrawing (4). The four sites where the count tool finds 09:43
 (builder 297's sites print: the number sum, the end at one tally, K3 at a place, and the field's end under call 8
 and record 107) each have a form here whose statement and proof reach no tally: 9, 6, 7 and 11. Statements 4, 5
 and 8 are the bridge to the old forms and use the tally by design. Auditor 081 seconded the typing as an ordinary
 representation of the ways of the already typed family (no new ruling needed to define these list operations).
 If it were instead read as a ruling that gives familyDrawing its meaning, it would count under record 125, one
 for one with 09:43. What is proved is the narrow tally representation the ends consume, not 09:43's whole
 historical claim on counts one and two at a time (Auditor 081). The record premise hrec, B01's hB01, the scope
 condition, h8 and h107 stay premises; nothing here proves them. What it does not do: call 24 (a place may hold a context
 more than once). The sentence says how a record reads repeats, not that a place holds them; AT22 does not follow
 from AT23, and the ledger is corrected.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheWaysOfAFamilyListedSideBySideEachMembersOneWayOnEachRingAndTheDrawingOfAListHowOftenEachMarkIsDrawnInIt
import Theorems.Thm_APFOccupant_a_familys_tally_is_the_one_reading_of_its_ways_under_which_a_member_reads_as_its_own_ways_and_families_drawn_side_by_side_add_so_19_November_09_43_follows
import Theorems.Thm_APFOccupant_the_ends_at_one_tally_and_at_K3_in_the_installed_sentences_own_scope_families_that_keep_no_record_of_their_members
import Theorems.Thm_APFOccupant_every_ring_at_a_place_is_held_follows_from_a_context_is_held_rings_and_a_place_is_the_family_of_contexts_at_a_point_the_fields_end_without_call_26

set_option autoImplicit false

namespace APFSib.FamilyDrawing

open APFOccupant.AnyRings APFOriented APFPaper5.K1.SideAndRing

/-- **1. Runs.** Row 517's drawing of a run of hops is the drawing of its list. -/
theorem the_drawing_of_a_run_is_the_drawing_of_its_list {d : ℕ} (w : List (Fin d × Bool)) :
    runDrawing w = listDrawing w := by
  funext h
  simp only [runDrawing, listDrawing, List.count_eq_countP]
  congr 2
  funext x
  by_cases hx : x = h <;> simp [hx]

/-- **3a. The drawing of two lists side by side is the sum of their drawings.** -/
theorem drawings_of_lists_side_by_side_add {X : Type*} [DecidableEq X] (l l' : List X) :
    listDrawing (l ++ l') = listDrawing l + listDrawing l' := by
  funext x
  simp [listDrawing, List.count_append]

variable {n : ℕ}

/-- **2. A member.** The drawing of a context's listed ways is its ways: each ring lists its one way once. -/
theorem the_drawing_of_a_contexts_listed_ways_is_its_ways (c : CtxN n) : listDrawing (waysList c) = waysN c := by
  funext v
  obtain ⟨k, a, b⟩ := v
  have hinj : Function.Injective (fun j : Fin n => (j, (c j).2 3, (c j).2 7)) := by
    intro j j' h
    exact congrArg Prod.fst h
  have hnd : (waysList c).Nodup := List.nodup_ofFn.mpr hinj
  have hmem : (k, a, b) ∈ waysList c ↔ ((c k).2 3 = a ∧ (c k).2 7 = b) := by
    unfold waysList
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨j, hj⟩
      simp only [Prod.mk.injEq] at hj
      obtain ⟨rfl, h3, h7⟩ := hj
      exact ⟨h3, h7⟩
    · rintro ⟨h3, h7⟩
      exact ⟨k, by simp [h3, h7]⟩
  simp only [listDrawing, waysN]
  rw [@List.Nodup.count _ instBEqOfDecidableEq _ _ _ hnd]
  by_cases h : (c k).2 3 = a ∧ (c k).2 7 = b
  · rw [if_pos (hmem.mpr h), if_pos h]
    simp
  · rw [if_neg (fun hm => h (hmem.mp hm)), if_neg h]
    simp

/-- **3b. Families drawn side by side add.** -/
theorem families_drawn_side_by_side_add (f f' : FamilyN n) :
    familyDrawing (f ++ f') = familyDrawing f + familyDrawing f' := by
  unfold familyDrawing familyWays
  rw [List.flatMap_append, drawings_of_lists_side_by_side_add]

/-- **3c. Nothing drawn draws nothing.** -/
theorem nothing_drawn_draws_nothing : familyDrawing ([] : FamilyN n) = 0 := by
  funext v
  simp [familyDrawing, familyWays, listDrawing]

/-- **4. The identification.** The drawing of a family's ways is its tally. -/
theorem the_drawing_of_a_familys_ways_is_its_tally (fam : FamilyN n) : familyDrawing fam = tallyN fam := by
  induction fam with
  | nil => rw [nothing_drawn_draws_nothing, nothing_drawn_tallies_nought]
  | cons c f ih =>
    have e : familyDrawing (c :: f) = listDrawing (waysList c) + familyDrawing f := by
      unfold familyDrawing familyWays
      rw [List.flatMap_cons, drawings_of_lists_side_by_side_add]
    rw [e, ih, the_drawing_of_a_contexts_listed_ways_is_its_ways]
    simp [tallyN]

/-- **5. Row 560's premises hold of the drawing as theorems,** and row 560's statement 6 gives the identification
again. -/
theorem row_560s_premises_hold_of_the_drawing :
    (∀ c : CtxN n, familyDrawing [c] = waysN c) ∧
      (∀ f f' : FamilyN n, familyDrawing (f ++ f') = familyDrawing f + familyDrawing f') ∧
      (familyDrawing : FamilyN n → WayN n → ℤ) = tallyN := by
  have hone : ∀ c : CtxN n, familyDrawing [c] = waysN c := by
    intro c
    rw [the_drawing_of_a_familys_ways_is_its_tally]
    exact a_members_tally_is_its_ways c
  exact ⟨hone, families_drawn_side_by_side_add,
    the_tally_is_the_one_side_by_side_reading_of_the_ways familyDrawing hone families_drawn_side_by_side_add⟩

/-- **6. The end at one tally, with no tally:** two families in scope whose ways have one drawing are one object. -/
theorem families_whose_ways_have_one_drawing_are_one_in_the_sentences_scope {O ι : Type*}
    (keepsNoMemberRecord : FamilyN n → Prop) (obj : FamilyN n → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hrec : ∀ k fam fam', keepsNoMemberRecord fam → keepsNoMemberRecord fam' →
      omult oppN (familyDrawing fam) = omult oppN (familyDrawing fam') → ρ k (obj fam) = ρ k (obj fam'))
    (fam fam' : FamilyN n) (hf : keepsNoMemberRecord fam) (hf' : keepsNoMemberRecord fam')
    (h : familyDrawing fam = familyDrawing fam') : obj fam = obj fam' :=
  hB01 _ _ fun k => hrec k fam fam' hf hf' (by rw [h])

/-- **7. K3's end at a place, with no tally:** two families in scope whose ways' drawings have one number are one
object. -/
theorem k3s_end_at_a_place_on_the_drawing_in_the_sentences_scope {O ι : Type*}
    (keepsNoMemberRecord : FamilyN n → Prop) (obj : FamilyN n → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hrec : ∀ k fam fam', keepsNoMemberRecord fam → keepsNoMemberRecord fam' →
      omult oppN (familyDrawing fam) = omult oppN (familyDrawing fam') → ρ k (obj fam) = ρ k (obj fam'))
    (fam fam' : FamilyN n) (hf : keepsNoMemberRecord fam) (hf' : keepsNoMemberRecord fam')
    (h : numN (familyDrawing fam) = numN (familyDrawing fam')) : obj fam = obj fam' :=
  hB01 _ _ fun k => hrec k fam fam' hf hf' ((one_number_exactly_when_one_oriented_multiplicity _ _).1 h)

/-- **8. Nothing is lost:** with the record premise said of the drawing, 6 and 7 give row 562's conclusions, and the
record premise said of the drawing is row 562's record premise. -/
theorem these_are_row_562s_ends {O ι : Type*}
    (keepsNoMemberRecord : FamilyN n → Prop) (obj : FamilyN n → O) (ρ : ι → O → Bool) :
    ((∀ k fam fam', keepsNoMemberRecord fam → keepsNoMemberRecord fam' →
        omult oppN (familyDrawing fam) = omult oppN (familyDrawing fam') → ρ k (obj fam) = ρ k (obj fam')) ↔
      (∀ k fam fam', keepsNoMemberRecord fam → keepsNoMemberRecord fam' →
        omult oppN (tallyN fam) = omult oppN (tallyN fam') → ρ k (obj fam) = ρ k (obj fam'))) ∧
    (∀ fam fam' : FamilyN n, (tallyN fam = tallyN fam' ↔ familyDrawing fam = familyDrawing fam') ∧
      (numN (tallyN fam) = numN (tallyN fam') ↔ numN (familyDrawing fam) = numN (familyDrawing fam'))) := by
  simp [the_drawing_of_a_familys_ways_is_its_tally]

/-- A member and the rest: the drawing of a family with one more member, with no tally. -/
theorem familyDrawing_cons (c : CtxN n) (f : FamilyN n) :
    familyDrawing (c :: f) = waysN c + familyDrawing f := by
  unfold familyDrawing familyWays
  rw [List.flatMap_cons, drawings_of_lists_side_by_side_add, the_drawing_of_a_contexts_listed_ways_is_its_ways]

/-- **9. A family's number is its members' sum,** said of the drawing of its ways, with no tally. -/
theorem a_familys_number_is_its_members_sum_on_the_drawing (fam : FamilyN n) :
    numN (familyDrawing fam) = (fam.map fun c => numN (waysN c)).sum := by
  induction fam with
  | nil => rw [nothing_drawn_draws_nothing]; simpa using numN_zero
  | cons c f ih => rw [familyDrawing_cons, numN_add, ih, List.map_cons, List.sum_cons]

/-- **10. A family of contexts of held rings, all knocked, has its drawing knocked,** with no tally. -/
theorem a_family_of_held_rings_knocked_has_its_drawing_knocked (fam : FamilyN n)
    (hs : ∀ c ∈ fam, ∀ k, held (c k)) : familyDrawing (fam.map knockCtx) = knockedN (familyDrawing fam) := by
  induction fam with
  | nil => funext v; simp [familyDrawing, familyWays, listDrawing, knockedN]
  | cons c f ih =>
    rw [List.map_cons, familyDrawing_cons, familyDrawing_cons,
      a_context_of_held_rings_knocked_holds_its_ways_knocked c (hs c (List.mem_cons_self ..)),
      ih fun d hd => hs d (List.mem_cons_of_mem _ hd)]
    funext v; simp [knockedN]

/-- **11. The field's end, on the drawing:** under call 8's held rings and record 107's family at a point, knocking
a place's family turns its drawing's number by `i` on every ring. Row 561's field end, with no tally. -/
theorem the_fields_end_under_call_8_and_record_107_on_the_drawing {Pt : Type*} (IsCtx : CtxN n → Prop)
    (h8 : ∀ c, IsCtx c → ∀ k, held (c k)) (FF : Pt → FamilyN n) (h107 : ∀ p, ∀ c ∈ FF p, IsCtx c) :
    ∀ p, numN (familyDrawing ((FF p).map knockCtx)) = fun k => ⟨0, 1⟩ * numN (familyDrawing (FF p)) k := by
  intro p
  rw [a_family_of_held_rings_knocked_has_its_drawing_knocked (FF p)
      (every_ring_at_a_place_is_held_from_call_8_and_record_107 IsCtx h8 FF h107 p),
    a_knocked_tallys_number_is_i_times]

end APFSib.FamilyDrawing

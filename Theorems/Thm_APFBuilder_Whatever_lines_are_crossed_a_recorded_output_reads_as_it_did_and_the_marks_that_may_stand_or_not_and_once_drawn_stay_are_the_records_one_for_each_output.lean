/-
name: APFBuilder_Whatever_lines_are_crossed_a_recorded_output_reads_as_it_did_and_the_marks_that_may_stand_or_not_and_once_drawn_stay_are_the_records_one_for_each_output
title: Whatever lines are crossed a recorded output reads as it did and the marks that may stand or not and once drawn stay are the records one for each output
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 24 December 2026, on the author's word of 13:24 ("Let's get b06 first"), with the strict rule taken from Auditor 330, passed by Auditor 332 and landed on record 284. The form of rings and movers is Sib's (rows 5625 and 5626). No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Of every mark of the page it is asked whether it may stand or not, and whether, once drawn, it stays whatever lines are crossed. A page tells the truth when each output whose record stands, stands marked.
 Proved here: crossLines_append, crossLines_cons, crossLines_one, what_is_recorded_stays, the_truth_stays, a_blank_page_tells_the_truth, lines_of_rings_and_movers, nothing_holds_a_blank_page, any_outputs_from_any, ringMarks_tell, liftMarks_tell, gateMarks_tell, cellMarks_tell, the_list_is_whole, one_record_each, a_record_stands, told_by_the_rings, the_other_marks, some_page_shows, the_marks_that_stay.
note: It carries the drawn example of record 284, whose scope stands word for word in the note of the file that has its ends. One drawn example, and nothing of the world: B06 stays installed as it is. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheMarksOfThePageOneByOneAndWhatItIsToBeARecordAndToTellTheTruth
import Theorems.Thm_APFBuilder_With_the_records_drawn_in_marks_too_a_line_goes_as_on_the_tree_or_is_held_back_by_a_record_it_would_move_and_a_record_is_drawn_just_when_its_output_stands_marked
import Definitions.Def_APFBuilder_ThePageWithRingsAndMoversAndRecordsAllDrawnInMarksAndLinesThatARecordHoldsBack

set_option autoImplicit false

namespace APFBuilder.TheBookDrawn

open APFSib.TheMoverDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld hiding step

variable {n : ℕ}

theorem crossLines_append (w w' : List (PName n)) (z : Page n) : crossLines (w ++ w') z = crossLines w' (crossLines w z) := List.foldl_append ..

theorem crossLines_cons (ℓ : PName n) (w : List (PName n)) (z : Page n) : crossLines (ℓ :: w) z = crossLines w (crossLine ℓ z) := List.foldl_cons ..

theorem crossLines_one (ℓ : PName n) (z : Page n) : crossLines [ℓ] z = crossLine ℓ z := rfl

/-- **3. Whatever lines are crossed, a settled page is left settled, no record that stood is gone, and every recorded output reads as it did.** Nobody has to forbid anything -/
theorem what_is_recorded_stays (w : List (PName n)) : ∀ (p : Fin (n + 1) → Out) (B : Finset (Rd n)),
    ∃ p' B', crossLines w (pageRest p B) = pageRest p' B' ∧ B ⊆ B' ∧ ∀ o ∈ B, dataOf p' o = dataOf p o := by
  induction w with
  | nil => exact fun p B => ⟨p, B, rfl, subset_rfl, fun _ _ => rfl⟩
  | cons ℓ w ih =>
    intro p B
    cases ℓ with
    | inl ℓ =>
      obtain ⟨p', B', e, h, k⟩ := ih (if held B ℓ = true then p else doesTo (twoMovers n) ℓ p) B
      refine ⟨p', B', by rw [crossLines_cons, a_line_of_a_ring_or_a_mover, e], h, fun o ho => (k o ho).trans ?_⟩
      split_ifs with hh
      · rfl
      · exact what_comes_through (by simpa using hh) p ho
    | inr o =>
      obtain ⟨p', B', e, h, k⟩ := ih p (written o p B)
      have sub : B ⊆ written o p B := by rw [written]; split_ifs; exacts [Finset.subset_insert _ _, subset_rfl]
      exact ⟨p', B', by rw [crossLines_cons, a_records_line, e], subset_trans sub h, fun o ho => k o (sub ho)⟩

/-- **4. A page that tells the truth goes on telling it, whatever lines are crossed.** A blank page does, so every page that is come to from a blank one does -/
theorem the_truth_stays (w : List (PName n)) : ∀ z : Page n, SettledPage z → TellsTheTruth z → TellsTheTruth (crossLines w z) := by
  induction w with
  | nil => exact fun _ _ t => t
  | cons ℓ w ih =>
    intro z hz t
    rw [a_settled_page_is_told] at hz
    rw [crossLines_cons]
    have t' : ∀ o ∈ book z, dataOf (outOf z.form) o = true := t
    generalize outOf z.form = p at hz t'
    generalize book z = B at hz t'
    subst hz
    cases ℓ with
    | inl ℓ =>
      rw [a_line_of_a_ring_or_a_mover]
      refine ih _ (a_page_at_rest_is_settled _ _) fun o ho => ?_
      rw [book_rest] at ho
      show dataOf (if held B ℓ = true then p else _) o = true
      split_ifs with hh
      · exact t' o ho
      · rw [what_comes_through (by simpa using hh) p ho]; exact t' o ho
    | inr o' =>
      rw [a_records_line]
      refine ih _ (a_page_at_rest_is_settled _ _) fun o ho => ?_
      rw [book_rest, written] at ho
      show dataOf p o = true
      split_ifs at ho with hh
      · rcases Finset.mem_insert.1 ho with rfl | h
        exacts [hh, t' o h]
      · exact t' o ho

theorem a_blank_page_tells_the_truth (p : Fin (n + 1) → Out) : TellsTheTruth (pageRest p ∅) := fun o ho => by rw [book_rest] at ho; exact absurd ho (Finset.notMem_empty o)

/-- lines that all come through do what they do on the tree -/
theorem lines_of_rings_and_movers (w : List (Name (n + 1) 2)) : ∀ (p : Fin (n + 1) → Out) (B : Finset (Rd n)), (∀ ℓ ∈ w, held B ℓ = false) →
    crossLines (w.map Sum.inl) (pageRest p B) = pageRest (runs (twoMovers n) w p) B := by
  induction w with
  | nil => exact fun _ _ _ => rfl
  | cons ℓ w ih =>
    intro p B h
    rw [List.map_cons, crossLines_cons, a_line_of_a_ring_or_a_mover, h ℓ List.mem_cons_self, if_neg (by simp), ih _ _ fun k hk => h k (List.mem_cons_of_mem _ hk)]; rfl

theorem nothing_holds_a_blank_page (ℓ : Name (n + 1) 2) : held (∅ : Finset (Rd n)) ℓ = false := by simp [held]

/-- the rings can be brought from any outputs to any others -/
theorem any_outputs_from_any (p p' : Fin (n + 1) → Out) : ∃ w : List (Name (n + 1) 2), runs (twoMovers n) w p = p' := by
  have t : ∀ a b : Out, ∃ k : Fin 4, on^[k.val] a = b := by decide
  choose e he using fun r => t (p r) (p' r)
  obtain ⟨w, hw⟩ := knocks_run (twoMovers n) fun r => (e r).val
  exact ⟨w, by rw [hw]; exact funext he⟩

theorem ringMarks_tell {x y : Ring} (h : ringMarks x = ringMarks y) : x = y := by
  have e := fun i => congrFun h i
  obtain ⟨⟩ := x; obtain ⟨⟩ := y
  simp only [Ring.mk.injEq]
  exact ⟨e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12, e 13, e 14, e 15, e 16⟩

theorem liftMarks_tell {x y : Lift} (h : liftMarks x = liftMarks y) : x = y := by
  have e := fun i => congrFun h i
  obtain ⟨⟩ := x; obtain ⟨⟩ := y
  simp only [Lift.mk.injEq]
  exact ⟨e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12, e 13, e 14, e 15, e 16, e 17, e 18⟩

theorem gateMarks_tell {x y : Gate} (h : gateMarks x = gateMarks y) : x = y := by
  have e := fun i => congrFun h i
  obtain ⟨⟩ := x; obtain ⟨⟩ := y
  simp only [Gate.mk.injEq]
  exact ⟨e 0, e 1⟩

theorem cellMarks_tell {x y : Cell} (h : cellMarks x = cellMarks y) : x = y := by
  have e := fun i => congrFun h i
  obtain ⟨⟩ := x; obtain ⟨⟩ := y
  simp only [Cell.mk.injEq]
  exact ⟨e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8⟩

/-- **the list leaves no mark out:** two pages with the same marks standing are one page -/
theorem the_list_is_whole {z z' : Page n} (h : ∀ μ, stands μ z = stands μ z') : z = z' :=
  Page.ext (funext fun r => Prod.ext (ringMarks_tell (funext fun i => h (.inl (r, i)))) (funext fun j => liftMarks_tell (funext fun i => h (.inr (.inl ((r, j), i))))))
    (funext fun ℓ => gateMarks_tell (funext fun i => h (.inr (.inr (.inl (ℓ, i)))))) (funext fun o => cellMarks_tell (funext fun i => h (.inr (.inr (.inr (o, i))))))

theorem one_record_each : Function.Injective (recordOf (n := n)) := fun o o' h => by simpa [recordOf] using h

theorem a_record_stands (o : Rd n) (z : Page n) : stands (recordOf o) z = true ↔ o ∈ book z := by
  show (z.places o).k = true ↔ _
  simp [book]

theorem told_by_the_rings : ∀ (b κ κ' : Bool) (p q : Out) (i : Fin 9), i ≠ 7 → i ≠ 8 → cellMarks (cellRest b κ p q) i = cellMarks (cellRest b κ' p q) i := by
  decide +kernel

/-- save for the two marks where a record is, what stands on a page at rest is told by the outputs -/
theorem the_other_marks (μ : Mark n) (h : ∀ o, μ ≠ .inr (.inr (.inr (o, 7))) ∧ μ ≠ .inr (.inr (.inr (o, 8)))) (p : Fin (n + 1) → Out) (B B' : Finset (Rd n)) :
    stands μ (pageRest p B) = stands μ (pageRest p B') := by
  have rings : ∀ B : Finset (Rd n), (pageRest p B).form = rest (twoMovers n) p := fun _ => rfl
  have lines : ∀ B : Finset (Rd n), (pageRest p B).gates = fun _ => ⟨true, false⟩ := fun _ => rfl
  rcases μ with ⟨r, i⟩ | ⟨⟨r, j⟩, i⟩ | ⟨ℓ, i⟩ | ⟨o, i⟩
  · simp only [stands, rings]
  · simp only [stands, rings]
  · simp only [stands, lines]
  · obtain ⟨h7, h8⟩ := h o
    exact told_by_the_rings _ _ _ _ _ i (fun e => h7 (by rw [e])) fun e => h8 (by rw [e])

theorem some_page_shows (o : Rd n) : ∃ p : Fin (n + 1) → Out, dataOf p o = true := by
  refine ⟨fun r => if r = 0 then (false, false) else (true, true), ?_⟩
  rw [dataOf_eq]; obtain ⟨r, b⟩ := o; cases b <;> simp [seenAs, against]

/-- **5. The records are found, and need not be chosen.** Of all the marks of the page, those that may stand or not and that stay once they are drawn are the records in the
book, one for each output of the data, and no others. -/
theorem the_marks_that_stay (μ : Mark n) : IsARecord μ ↔ ∃ o, μ = recordOf o := by
  constructor
  · rintro ⟨⟨⟨z, hz, sz⟩, z', hz', sz'⟩, stay⟩
    rw [a_settled_page_is_told] at hz hz'
    by_contra hc
    push Not at hc
    by_cases h7 : ∃ o, μ = .inr (.inr (.inr (o, 7)))
    · obtain ⟨o, rfl⟩ := h7
      obtain ⟨p, hp⟩ := some_page_shows o
      have := stay (pageRest p ∅) (a_page_at_rest_is_settled _ _) (by simp [stands, cellMarks, pageRest, cellRest]) [Sum.inr o]
      rw [crossLines_one, a_records_line, written, if_pos hp] at this
      simp [stands, cellMarks, pageRest, cellRest] at this
    · push Not at h7
      have o' := fun o => And.intro (h7 o) (hc o)
      obtain ⟨w, hw⟩ := any_outputs_from_any (outOf z.form) (outOf z'.form)
      rw [hz, the_other_marks μ o' _ _ ∅] at sz
      have := stay _ (a_page_at_rest_is_settled _ _) sz (w.map Sum.inl)
      rw [lines_of_rings_and_movers _ _ _ fun ℓ _ => nothing_holds_a_blank_page ℓ, hw, the_other_marks μ o' _ _ (book z'), ← hz', sz'] at this
      exact absurd this (by simp)
  · rintro ⟨o, rfl⟩
    refine ⟨⟨⟨pageRest (fun _ => (false, false)) {o}, a_page_at_rest_is_settled _ _, ?_⟩, pageRest (fun _ => (false, false)) ∅, a_page_at_rest_is_settled _ _, ?_⟩, ?_⟩
    · rw [a_record_stands, book_rest]; exact Finset.mem_singleton_self o
    · rw [Bool.eq_false_iff, Ne, a_record_stands, book_rest]; exact Finset.notMem_empty o
    · intro z hz sz w
      rw [a_settled_page_is_told] at hz
      rw [a_record_stands] at sz
      obtain ⟨p', B', e, h, _⟩ := what_is_recorded_stays w (outOf z.form) (book z)
      rw [hz, e, a_record_stands, book_rest]; exact h sz

end APFBuilder.TheBookDrawn

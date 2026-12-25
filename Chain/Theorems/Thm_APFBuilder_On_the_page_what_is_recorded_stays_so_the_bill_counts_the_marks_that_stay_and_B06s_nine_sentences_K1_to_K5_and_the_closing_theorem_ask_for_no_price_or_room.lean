/-
name: APFBuilder_On_the_page_what_is_recorded_stays_so_the_bill_counts_the_marks_that_stay_and_B06s_nine_sentences_K1_to_K5_and_the_closing_theorem_ask_for_no_price_or_room
title: On the page what is recorded stays so the bill counts the marks that stay and B06s nine sentences K1 to K5 and the closing theorem ask for no price or room
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 24 December 2026, on the author's word of 13:24 ("Let's get b06 first"), with the strict rule taken from Auditor 330, passed by Auditor 332 and landed on record 284. The form of rings and movers is Sib's (rows 5625 and 5626). No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The rule of the book is read off the page, and is strict in the sense of record 271. The price is one for each mark, and the room is the number of places. The nine sentences are those typed on the tree, for one ring of data or more. K1 to K5 and the closing theorem are those of row 5631 with this rule, price and room put in.
 Proved here: dataOf_outOf, run_and_runs, lines_that_come_through, what_the_page_lets_by_is_strict, no_free_change, the_test_of_330, a_trial_on_the_page_is_strict, asPage_settled, a_hold_on_the_page, a_drawing_on_the_page, a_trial_on_the_page, what_a_trial_records_is_so, recordsThatStand_eq, the_bill_is_a_count_of_marks, the_places, never_more_than_the_places, there_is_room, B06_holds_of_the_page, K1_on_the_page, K2_on_the_page, K3_on_the_page, K4_on_the_page, K5_on_the_page, the_closing_theorem_on_the_page, the_fields_end_on_the_page, the_older_K5_on_the_page.
note: The scope, after that of record 283, in the words the author approved (record 284, Auditor 332; the last sentence is the builder's): "We give each relative data output one place. We cross one line at a time and let the page settle. A positive draw sets the place when its output is marked. An attempt on an unmarked output gives no draw. Nothing erases a place. Either record of a data ring blocks its own line. Any record blocks the reference and both movers, even where simultaneous motion would preserve the answers. Thus every recorded output keeps its reading. We charge one unit per distinct address positively drawn over the whole history. Blocked attempts and failed pulses add no charge. Repeating a draw adds no second charge. There are two places per data ring and that is the room. A continuation must run from the state reached and fit with everything spent. These are choices in this example. B06 remains for any claim about the world." No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheRuleThatThePageHasAndTheLinesOfATrialAndTheRecordsThatStand
import Theorems.Thm_APFBuilder_On_a_blank_page_every_hold_is_done_by_lines_that_all_come_through
import Definitions.Def_APFBuilder_WhatItIsForLinesToDoAHoldWhileRecordsStand

set_option autoImplicit false

namespace APFBuilder.TheBookDrawn

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant APFB06.SentenceBySentence

open APFSib.TheMoverDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFBuilder.OccupantRebuilt APFBuilder.AnyRule APFSib.OnMarks

open APFSib.HeldRingWorld hiding step

variable {g h : ℕ}

theorem dataOf_outOf (x : Form (g + 1) 2) : dataOf (outOf x) = readAgainst (reads x) := by rw [dataOf, reads_out]

theorem run_and_runs (w : List (Name (g + 1) 2)) (x : Form (g + 1) 2) (hx : Settled (twoMovers g) x) : outOf (run (twoMovers g) w x) = runs (twoMovers g) w (outOf x) :=
  asOuts_inj (by rw [← reads_out, reads_run _ _ hx])

theorem lines_that_come_through {K : Finset (Rd g)} (w : List (Name (g + 1) 2)) : ∀ p : Fin (g + 1) → Out, (∀ ℓ ∈ w, held K ℓ = false) →
    ∀ o ∈ K, dataOf (runs (twoMovers g) w p) o = dataOf p o := by
  induction w with
  | nil => exact fun _ _ _ _ => rfl
  | cons ℓ w ih =>
    intro p hw o ho
    exact (ih _ (fun k hk => hw k (List.mem_cons_of_mem _ hk)) o ho).trans (what_comes_through (hw ℓ List.mem_cons_self) p ho)

/-- **6. The page keeps the strict rule by itself** (record 271, row 5597). What can be done while records stand leaves every recorded output as it was, whatever the rings read -/
theorem what_the_page_lets_by_is_strict {K : Finset (Rd g)} {H : Hold (g + 1)} {r : Outs g} (h : thePages.runs K H r) : APFBuilder.StrictStep.strict.runs K H r := by
  obtain ⟨w, hw, hd⟩ := h
  intro o ho q
  have e : q = reads (rest (twoMovers g) fun r => (q (r, false), q (r, true))) := by
    rw [reads_rest]; funext ⟨r, b⟩; cases b <;> simp [asOuts]
  have k := hd _ (a_rest_is_settled (twoMovers g) fun r => (q (r, false), q (r, true)))
  rw [← e] at k
  rw [← k, ← dataOf_outOf, run_and_runs _ _ (a_rest_is_settled _ _), lines_that_come_through w _ hw o ho, dataOf_outOf, ← e]

/-- so a hold that would change a recorded output, at some reading of the rings, cannot be done -/
theorem no_free_change {K : Finset (Rd g)} {H : Hold (g + 1)} {r : Outs g} {o : Rd g} (ho : o ∈ K) (q : Outs (g + 1)) (c : readAgainst (H.act q) o ≠ readAgainst q o) :
    ¬ thePages.runs K H r := fun h => c (what_the_page_lets_by_is_strict h o ho q)

/-- the test of Auditor 330: one data ring, both its outputs recorded, and then that ring alone knocked once. It cannot be done -/
theorem the_test_of_330 (r : Outs 1) : ¬ thePages.runs (Finset.univ : Finset (Rd 1)) ⟨1, ![false, true], ![false, true]⟩ r :=
  no_free_change (o := (0, false)) (Finset.mem_univ _) (fun q => ![![false, false], ![true, true]] q.1 (if q.2 then 1 else 0)) (by decide)

/-- a trial that goes on the page goes, step for step, by the strict rule -/
theorem a_trial_on_the_page_is_strict : ∀ {g h : ℕ} (w : Word Fr g h) (x : StM byCrossings g) (y : StM byCrossings h),
    Executes (@stepAny thePages byCrossings) w x y → Executes (@stepAny APFBuilder.StrictStep.strict byCrossings) w x y
  | _, _, .nil _, _, _, s => s
  | _, _, .cons (.hold _) w, _, y, s => by
    obtain ⟨z, s1, s2⟩ := s
    exact ⟨z, ⟨s1.1, what_the_page_lets_by_is_strict s1.2⟩, a_trial_on_the_page_is_strict w z y s2⟩
  | _, _, .cons (.draw _) w, _, y, s => by
    obtain ⟨z, s1, s2⟩ := s
    exact ⟨z, s1, a_trial_on_the_page_is_strict w z y s2⟩

theorem asPage_settled (x : StM byCrossings g) : SettledPage (asPage x) := a_page_at_rest_is_settled _ _

/-- **7. One act of the tree is the crossing of its lines on the page** -/
theorem a_hold_on_the_page (H : Hold (g + 1)) (x y : StM byCrossings g) (s : @stepAny thePages byCrossings g g (.hold H) x y) :
    asPage y = crossLines (linesOf x.2 (.hold H)) (asPage x) ∧ y.2 = x.2 := by
  have e : ∃ w, DoesIt x.2 H w := s.2
  obtain ⟨c1, c2⟩ := e.choose_spec
  have r : outOf y.1.1 = runs (twoMovers g) e.choose (outOf x.1.1) := by
    refine asOuts_inj ?_
    rw [← reads_run _ _ x.1.2, c2 _ x.1.2, ← reads_out, s.1]
    exact byCrossings.acts g H x.1
  have b : y.2 = x.2 := (congrArg Prod.snd s.1).trans rfl
  refine ⟨?_, b⟩
  rw [asPage, r, b, linesOf, dif_pos e, asPage, lines_of_rings_and_movers _ _ _ c1]

theorem a_drawing_on_the_page (o : Rd g) (x y : StM byCrossings g) (s : @stepAny thePages byCrossings g g (.draw o) x y) :
    asPage y = crossLines (linesOf x.2 (.draw o)) (asPage x) ∧ y.2 = insert o x.2 := by
  have m : dataOf (outOf x.1.1) o = true := by rw [dataOf_outOf]; exact s.2
  have b : y.2 = insert o x.2 := (congrArg Prod.snd s.1).trans rfl
  have a : y.1 = x.1 := (congrArg Prod.fst s.1).trans rfl
  refine ⟨?_, b⟩
  rw [asPage, a, b, linesOf, crossLines_one, asPage, a_records_line, written, if_pos m]

/-- **8. A whole trial on the page.** Where the tree's trial goes from one state to another, its lines take the one page to the other. What stands in the book at the end is what
stood there, and the outputs the trial has drawn -/
theorem a_trial_on_the_page : ∀ {g h : ℕ} (w : Word Fr g h) (x : StM byCrossings g) (y : StM byCrossings h), Executes (@stepAny thePages byCrossings) w x y →
    ∃ e : g = h, asPage y = e ▸ crossLines (linesOfAll x.2 w) (asPage x) ∧ y.2 = e ▸ (x.2 ∪ drawn w)
  | _, _, .nil _, x, y, s => ⟨rfl, by subst s; rfl, by subst s; exact (Finset.union_empty _).symm⟩
  | _, _, .cons (.hold H) w, x, y, s => by
    obtain ⟨z, s1, s2⟩ := s
    obtain ⟨e, e1, e2⟩ := a_trial_on_the_page w z y s2
    subst e
    obtain ⟨f1, b⟩ := a_hold_on_the_page H x z s1
    have e1' : asPage y = crossLines (linesOfAll z.2 w) (asPage z) := e1
    have e2' : y.2 = z.2 ∪ drawn w := e2
    refine ⟨rfl, ?_, ?_⟩
    · show _ = crossLines _ _
      rw [linesOfAll, crossLines_append, e1', f1, b]
    · show _ = x.2 ∪ drawn w
      rw [e2', b]
  | _, _, .cons (.draw o) w, x, y, s => by
    obtain ⟨z, s1, s2⟩ := s
    obtain ⟨e, e1, e2⟩ := a_trial_on_the_page w z y s2
    subst e
    obtain ⟨f1, b⟩ := a_drawing_on_the_page o x z s1
    have e1' : asPage y = crossLines (linesOfAll z.2 w) (asPage z) := e1
    have e2' : y.2 = z.2 ∪ drawn w := e2
    refine ⟨rfl, ?_, ?_⟩
    · show _ = crossLines _ _
      rw [linesOfAll, crossLines_append, e1', f1, b]
    · show _ = x.2 ∪ insert o (drawn w)
      rw [e2', b, Finset.insert_union, Finset.union_insert]

/-- **9. What a trial records is so when it ends, and what was recorded before it still is.** Started from a page that tells the truth, a trial ends on one that does. And every output
recorded before reads after it as it read then -/
theorem what_a_trial_records_is_so (w : Word Fr g g) (x y : StM byCrossings g) (s : Executes (@stepAny thePages byCrossings) w x y) :
    (∀ o ∈ x.2, readAgainst (byCrossings.outs g y.1) o = readAgainst (byCrossings.outs g x.1) o) ∧
      ((∀ o ∈ x.2, readAgainst (byCrossings.outs g x.1) o = true) → ∀ o ∈ y.2, readAgainst (byCrossings.outs g y.1) o = true) := by
  obtain ⟨_, e1, -⟩ := a_trial_on_the_page w x y s
  have e : asPage y = crossLines (linesOfAll x.2 w) (asPage x) := e1
  have d : ∀ v : StM byCrossings g, dataOf (outOf v.1.1) = readAgainst (byCrossings.outs g v.1) := fun v => dataOf_outOf _
  constructor
  · intro o ho
    obtain ⟨p', B', a, _, k⟩ := what_is_recorded_stays (linesOfAll x.2 w) (outOf x.1.1) x.2
    have : outOf y.1.1 = p' := congrArg (fun z : Page g => outOf z.form) (e.trans a)
    rw [← d, ← d, this]; exact k o ho
  · intro t o ho
    have t0 : TellsTheTruth (asPage x) := fun o ho => by rw [asPage, book_rest] at ho; exact (congrFun (d x) o).trans (t o ho)
    have := the_truth_stays (linesOfAll x.2 w) _ (asPage_settled x) t0
    rw [← e] at this
    exact (congrFun (d y) o).symm.trans (this o (by rw [asPage, book_rest]; exact ho))

theorem recordsThatStand_eq (z : Page g) : recordsThatStand z = (book z).map ⟨recordOf, one_record_each⟩ := by
  classical
  ext μ
  simp only [recordsThatStand, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk, the_marks_that_stay]
  constructor
  · rintro ⟨⟨o, rfl⟩, h⟩; exact ⟨o, (a_record_stands o z).1 h, rfl⟩
  · rintro ⟨o, h, rfl⟩; exact ⟨⟨o, rfl⟩, (a_record_stands o z).2 h⟩

/-- **10. The bill is a count of marks.** What the tree charges for a trial from a blank book is its price for each mark of the page that stands at the end, may stand or not, and
once drawn stays drawn. Nothing else on the page is counted, and nothing is chosen but the price of one -/
theorem the_bill_is_a_count_of_marks (e : NNReal) (w : Word Fr g g) (x y : StM byCrossings g) (blank : x.2 = ∅) (s : Executes (@stepAny thePages byCrossings) w x y) :
    calibration e g (resource g ⟨g, w⟩) = e * (recordsThatStand (crossLines (linesOfAll x.2 w) (asPage x))).card := by
  obtain ⟨_, e1, e2⟩ := a_trial_on_the_page w x y s
  have e1' : asPage y = crossLines (linesOfAll x.2 w) (asPage x) := e1
  have e2' : y.2 = x.2 ∪ drawn w := e2
  rw [bill, recordsThatStand_eq, Finset.card_map, ← e1', asPage, book_rest, e2', blank, Finset.empty_union]

/-- the places for records on the page: two for each ring of the data -/
theorem the_places : Fintype.card (Rd g) = 2 * g := by simp [Fintype.card_prod, mul_comm]

/-- **11. There is room.** No page ever has more records standing than it has places for them -/
theorem never_more_than_the_places (z : Page g) : (recordsThatStand z).card ≤ 2 * g := by
  rw [recordsThatStand_eq, Finset.card_map, ← the_places]; exact Finset.card_le_univ _

theorem there_is_room (g : ℕ) : (1 : NNReal) * (2 * g : ℕ) ≤ room g := by rw [one_mul, room]

/-- **12. B06's nine sentences, as they are typed on the tree, are theorems of the page.** Nothing is assumed. The price is one for each mark, and the room is the places there are. The occupant
is the one that draws every output of the data. -/
theorem B06_holds_of_the_page (n : ℕ) (hn : 1 ≤ n) :
    APFBuilder.AnyObject.Sentences1To4 (@stepAny thePages byCrossings) resource (calibration 1) room (DF byCrossings) protocols (JF byCrossings) (actualJointF byCrossings)
        ⟨n, occupantF byCrossings n⟩ (whole n) ∧
      APFBuilder.AnyObject.Sentence5 (DF byCrossings) protocols keptFrag (sufficientF byCrossings) (usesF byCrossings) ∧
      APFBuilder.AnyObject.Sentence6 (DF byCrossings) protocols keptFrag (sufficientF byCrossings) (usesF byCrossings) (fun _ _ => True) ∧
      Sentence7 resource (calibration 1) keptFrag (fun _ => ((1 : NNReal) : ℝ)) ∧
      APFBuilder.AnyObject.Sentence8 (DF byCrossings) protocols keptFrag (sufficientF byCrossings) (usesF byCrossings) (fun _ _ => True) ∧
      APFBuilder.AnyObject.Sentence9 (DF byCrossings) protocols keptFrag (sufficientF byCrossings) (usesF byCrossings) (fun _ _ => True) ⟨n, occupantF byCrossings n⟩ (whole n) :=
  letI := thePages
  ⟨sentences_1_to_4F byCrossings 1 room there_is_room n hn, sentence_5F _, sentence_6F _, sentence_7F 1 one_pos, sentence_8F _, sentence_9F _ n⟩

section Ends

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

theorem K1_on_the_page (n : ℕ) (hn : 1 ≤ n) : letI := thePages; K1Says byCrossings 1 room n :=
  letI := thePages; K1_by_crossings 1 room there_is_room one_pos n hn

theorem K2_on_the_page {n : ℕ} (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (hn : 2 ≤ n) :
    letI := thePages; type_of% (K2_by_crossings 1 room there_is_room T hT one_pos hn) := letI := thePages; K2_by_crossings 1 room there_is_room T hT one_pos hn

theorem K3_on_the_page {n : ℕ} (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (hn : 2 ≤ n) :
    letI := thePages; type_of% (K3_by_crossings 1 T hT one_pos hn) := letI := thePages; K3_by_crossings 1 T hT one_pos hn

theorem K4_on_the_page {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (T₁ : Outs m → List (Hold m)) (h₁ : ∀ o, Tests (T₁ o) o) (T₂ : Outs n → List (Hold n))
    (h₂ : ∀ o, Tests (T₂ o) o) (T : Outs (m * n) → List (Hold (m * n))) (hT : ∀ o, Tests (T o) o) :
    letI := thePages; type_of% (K4_by_crossings 1 room there_is_room one_pos hm hn T₁ h₁ T₂ h₂ T hT) :=
  letI := thePages; K4_by_crossings 1 room there_is_room one_pos hm hn T₁ h₁ T₂ h₂ T hT

theorem K5_on_the_page {n : ℕ} (hn : 2 ≤ n) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) :
    letI := thePages; type_of% (K5_by_crossings 1 room there_is_room one_pos hn T hT N L hN hL E) := letI := thePages; K5_by_crossings 1 room there_is_room one_pos hn T hT N L hN hL E

theorem the_closing_theorem_on_the_page (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) :
    letI := thePages; type_of% (the_closing_theorem_by_crossings 1 room there_is_room one_pos T hT) := letI := thePages; the_closing_theorem_by_crossings 1 room there_is_room one_pos T hT

end Ends

theorem the_fields_end_on_the_page {n : ℕ} (T : Outs n → APFSib.DrawnOccupant.DataRun n) (hT : APFSib.DrawnOccupant.MarksAll T) {Pt : Type*} (F : Pt → APFSib.Lines.Fam n) :
    type_of% (APFSib.Lines.r05_the_fields_end (eps := 1) T hT F) := APFSib.Lines.r05_the_fields_end (eps := 1) T hT F

theorem the_older_K5_on_the_page (T : Outs 2 → APFSib.DrawnOccupant.DataRun 2) (hT : APFSib.DrawnOccupant.MarksAll T) :
    type_of% (APFSib.Lines.r12_the_older_K5_on_two_data_rings (eps := 1) one_pos T hT) := APFSib.Lines.r12_the_older_K5_on_two_data_rings (eps := 1) one_pos T hT

end APFBuilder.TheBookDrawn

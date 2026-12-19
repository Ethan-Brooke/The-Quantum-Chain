/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_on_K1s_ring_118_states_are_reached_from_the_rests_and_read_at_marks_3_and_7_they_have_47_causal_states_at_mark_3_43_and_at_all_eight_marks_118
title: On K1's ring, 118 states are reached from the rests, and read at marks 3 and 7 they have 47 causal states, at
 mark 3 43, and at all eight marks 118
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 08:06 ("keep going until it's done"); the packet of 2026-12-18 computed these
 numbers and left them untyped. Prior work on file: row 527 (marks 3 and 7 tell the four held states apart, no one
 mark does); row 1566 and record 216 (E4's rests are its four held states); Sib's note of 15 December (at rest every
 inner mark is fixed by the two outputs, so only a reading between rests could part the ring from a number);
 Seeker 285 (a checked transition certificate on E4's raw states); Seekers 294 and 296 (on held pairs under
 knocks, the predictor has eight classes, sixteen with the alignment, using this seat's SameFuture).
status: theorems on supplied definitions and checked data. Research under record 196; no count change.
statement: in words.
 The machine in general.
 1. (a_class_map_carries_runs) A map of states to numbers that moves with the steps moves with every word.
 2. (a_class_map_that_moves_with_the_steps_and_reads_with_the_reading_with_words_parting_its_classes_counts_the_causal_states)
    If states are sorted into n classes, the classes move with the steps and read with the reading, every class is
    met, and for any two classes some word takes them to read apart, then there are exactly n causal states.
 3. (reading_through_a_one_to_one_map_leaves_the_causal_states_as_they_were)
 E4 on K1's ring.
 4. (the_code_of_a_state_gives_the_state_back)
 5. (K1s_knock_is_a_turn_of_the_side_and_four_steps_of_the_ring)
 6. (each_of_the_four_rests_is_held)
 7. (there_are_118_reached_states) From the four rests, turning the side over and single steps of the ring reach
    exactly 118 states.
 8. (read_at_marks_3_and_7_the_reached_states_have_47_causal_states)
 9. (read_at_mark_3_alone_the_reached_states_have_43_causal_states)
 10. (read_at_all_eight_marks_every_reached_state_is_its_own_causal_state) 118.
 All 512 states, reached or not: the three companion files.
 The rest are lemmas and checks: each check is a finite table, evaluated by the kernel.
note: What it shows. Read only at its two outputs, the 118 reached states fall into 47 classes of one future, and no
 word of moves and no later reading of the outputs ever parts two states of one class. Read at all eight marks,
 none merge. So between rests the ring holds more than its outputs will ever show: the open question of 15
 December (does anything read the ring mid-knock?) now has a size. What it does not show: that the two moves are
 words that B06 allows (MSG 498 leaves the single step and the side turned alone as circuit commands); anything
 about the knock's own predictor (Seekers 294, 296); a derivation of E4. Checked by decide +kernel on finite
 tables; the tables were found by search and are checked, not trusted.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_E4OnK1sSideAndRingTwoMovesTheStatesReachedFromTheRestsThreeReadingsAndCertificatesOfTheirCausalStates
import Theorems.Thm_APFSib_the_minimal_predictor_is_unique_and_on_a_ring_with_local_turns_its_causal_states_are_the_strings_with_every_member_raw
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card

set_option autoImplicit false

namespace APFSib.Predictor
variable {S A O : Type}

theorem a_class_map_carries_runs (step : A → S → S) (c : S → ℕ) (T : A → ℕ → ℕ)
    (hT : ∀ a x, c (step a x) = T a (c x)) (w : List A) (x : S) : c (run step w x) = run T w (c x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact (ih (step a x)).trans (by rw [hT]; rfl)

theorem a_class_map_that_moves_with_the_steps_and_reads_with_the_reading_with_words_parting_its_classes_counts_the_causal_states (step : A → S → S) (read : S → O) (n : ℕ) (c : S → ℕ) (T : A → ℕ → ℕ) (Rd : ℕ → O)
    (hT : ∀ a x, c (step a x) = T a (c x)) (hR : ∀ x, read x = Rd (c x)) (hlt : ∀ x, c x < n)
    (hon : ∀ i, i < n → ∃ x, c x = i)
    (hsep : ∀ i j, i < n → j < n → i ≠ j → ∃ w : List A, Rd (run T w i) ≠ Rd (run T w j)) :
    Nat.card (CausalState step read) = n := by
  have hrun := a_class_map_carries_runs step c T hT
  have same : ∀ x y, SameFuture step read x y ↔ c x = c y := by
    intro x y
    constructor
    · intro h
      by_contra hne
      obtain ⟨w, hw⟩ := hsep _ _ (hlt x) (hlt y) hne
      apply hw
      have := h w
      rwa [hR, hR, hrun, hrun] at this
    · intro h w
      rw [hR, hR, hrun, hrun, h]
  let f : CausalState step read → Fin n :=
    Quotient.lift (fun x => (⟨c x, hlt x⟩ : Fin n)) (fun x y h => Fin.ext ((same x y).1 h))
  have hf : Function.Bijective f := by
    constructor
    · intro p q hpq
      induction p using Quotient.inductionOn with
      | h x =>
        induction q using Quotient.inductionOn with
        | h y => exact Quotient.sound ((same x y).2 (congrArg Fin.val hpq))
    · intro i
      obtain ⟨x, hx⟩ := hon i.val i.isLt
      exact ⟨Quotient.mk _ x, Fin.ext hx⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_fin]

theorem reading_through_a_one_to_one_map_leaves_the_causal_states_as_they_were {O' : Type} (step : A → S → S) (read : S → O) (g : O → O') (hg : Function.Injective g) :
    Nat.card (CausalState step (g ∘ read)) = Nat.card (CausalState step read) :=
  Nat.card_congr (Quotient.congr (Equiv.refl S) fun _ _ =>
    ⟨fun h w => hg (h w), fun h w => congrArg g (h w)⟩)
end APFSib.Predictor

namespace APFSib.E4Ring
open LawsOfForm APFSib.Predictor

theorem the_code_of_a_state_gives_the_state_back (z : St) : ofCode (code z) = z := by
  obtain ⟨a, s⟩ := z
  have e : s = ![s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7] := by funext i; fin_cases i <;> rfl
  rw [e]
  generalize s 0 = b0; generalize s 1 = b1; generalize s 2 = b2; generalize s 3 = b3
  generalize s 4 = b4; generalize s 5 = b5; generalize s 6 = b6; generalize s 7 = b7
  revert a b0 b1 b2 b3 b4 b5 b6 b7
  decide +kernel

theorem K1s_knock_is_a_turn_of_the_side_and_four_steps_of_the_ring (z : St) : APFPaper5.K1.SideAndRing.knock z = run move [false, true, true, true, true] z := by
  rfl

theorem each_of_the_four_rests_is_held (j : Fin 4) : APFPaper5.K1.SideAndRing.held (rest j) := by
  show eightStep (rest j).1 (rest j).2 = (rest j).2
  revert j; decide +kernel

theorem a_run_from_a_reached_state_is_reached (w : List Bool) {z : St} (h : Reached z) :
    Reached (run move w z) := by
  induction w generalizing z with
  | nil => exact h
  | cons m w ih => exact ih (Reached.byMove m h)

theorem a_move_from_a_listed_state_is_listed : codes.all (fun k => codes.contains (code (move false (ofCode k))) &&
    codes.contains (code (move true (ofCode k)))) = true := by decide +kernel

theorem each_entry_reaches_its_code : entries.map (fun e => code (run move e.2 (rest e.1))) = codes := by decide +kernel

theorem a_reached_state_is_listed {z : St} (h : Reached z) : code z ∈ codes := by
  induction h with
  | fromRest j => revert j; decide +kernel
  | byMove m h ih =>
    rename_i z
    have hc := List.all_eq_true.1 a_move_from_a_listed_state_is_listed (code z) ih
    rw [← the_code_of_a_state_gives_the_state_back z]
    cases m <;> simp_all

theorem a_listed_code_is_reached (k : ℕ) (hk : k ∈ codes) : Reached (ofCode k) ∧ code (ofCode k) = k := by
  rw [← each_entry_reaches_its_code, List.mem_map] at hk
  obtain ⟨e, -, rfl⟩ := hk
  rw [the_code_of_a_state_gives_the_state_back]
  exact ⟨a_run_from_a_reached_state_is_reached _ (Reached.fromRest _), rfl⟩

theorem what_holds_at_every_listed_state_holds_at_every_reached_state (P : St → Prop) [DecidablePred P] (hcheck : codes.all (fun k => decide (P (ofCode k))) = true)
    (z : St) (hz : Reached z) : P z := by
  have := List.all_eq_true.1 hcheck _ (a_reached_state_is_listed hz)
  rw [the_code_of_a_state_gives_the_state_back] at this
  exact of_decide_eq_true this

theorem the_listed_codes_are_distinct : codes.Nodup := by decide +kernel

theorem there_are_118_reached_states : Nat.card RSt = 118 := by
  let e : RSt ≃ {k // k ∈ codes.toFinset} :=
    { toFun := fun z => ⟨code z.1, List.mem_toFinset.2 (a_reached_state_is_listed z.2)⟩
      invFun := fun k => ⟨ofCode k.1, (a_listed_code_is_reached k.1 (List.mem_toFinset.1 k.2)).1⟩
      left_inv := fun z => Subtype.ext (the_code_of_a_state_gives_the_state_back z.1)
      right_inv := fun k => Subtype.ext (a_listed_code_is_reached k.1 (List.mem_toFinset.1 k.2)).2 }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup the_listed_codes_are_distinct]
  rfl

theorem mem_allPairs (n i j : ℕ) (h : i < j) (hj : j < n) : (i, j) ∈ allPairs n := by
  simp only [allPairs, pairsOf, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  exact ⟨i, by omega, j, ⟨by omega, h⟩, rfl⟩

theorem the_listed_words_part_every_two_classes {O : Type} [DecidableEq O] (n : ℕ) (T : Bool → ℕ → ℕ) (Rd : ℕ → O)
    (rows : List (List (ℕ × List Bool))) (h : (allPairs n).all (sepOK T Rd rows) = true) :
    ∀ i j, i < n → j < n → i ≠ j → ∃ w : List Bool, Rd (run T w i) ≠ Rd (run T w j) := by
  have key : ∀ i j, i < j → j < n → ∃ w : List Bool, Rd (run T w i) ≠ Rd (run T w j) := by
    intro i j hij hj
    have hp := List.all_eq_true.1 h _ (mem_allPairs n i j hij hj)
    simp only [sepOK, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hp
    rcases hp with hp | ⟨t, -, -, h3⟩
    · exact ⟨[], hp⟩
    · exact ⟨t.2, h3⟩
  intro i j hi hj hne
  rcases Nat.lt_or_gt_of_ne hne with h' | h'
  · exact key i j h' hj
  · obtain ⟨w, hw⟩ := key j i h' hi
    exact ⟨w, Ne.symm hw⟩

theorem every_class_at_marks_3_and_7_is_met : (List.range 47).all (fun i => codes.any fun k => classOf clsmarks37 k == i) = true := by
  decide +kernel

theorem the_words_at_marks_3_and_7_part_every_two_classes : (allPairs 47).all (sepOK (fun m i => look (tabmarks37 m) i) (fun i => rdmarks37.getD i (false, false)) sepmarks37) = true := by
  decide +kernel

theorem read_at_marks_3_and_7_the_reached_states_have_47_causal_states : Nat.card (CausalState reachMove marks37) = 47 := by
  refine a_class_map_that_moves_with_the_steps_and_reads_with_the_reading_with_words_parting_its_classes_counts_the_causal_states reachMove marks37 47 (fun z => classOf clsmarks37 (code z.1)) (fun m i => look (tabmarks37 m) i)
    (fun i => rdmarks37.getD i (false, false)) ?_ ?_ ?_ ?_ (the_listed_words_part_every_two_classes 47 _ _ _ the_words_at_marks_3_and_7_part_every_two_classes)
  · intro m z
    exact what_holds_at_every_listed_state_holds_at_every_reached_state (fun z => ∀ m, classOf clsmarks37 (code (move m z)) = look (tabmarks37 m) (classOf clsmarks37 (code z)))
      (by decide +kernel) z.1 z.2 m
  · intro z
    exact what_holds_at_every_listed_state_holds_at_every_reached_state (fun z => (z.2 3, z.2 7) = rdmarks37.getD (classOf clsmarks37 (code z)) (false, false))
      (by decide +kernel) z.1 z.2
  · intro z
    exact what_holds_at_every_listed_state_holds_at_every_reached_state (fun z => classOf clsmarks37 (code z) < 47) (by decide +kernel) z.1 z.2
  · intro i hi
    have := List.all_eq_true.1 every_class_at_marks_3_and_7_is_met i (List.mem_range.2 hi)
    simp only [List.any_eq_true, beq_iff_eq] at this
    obtain ⟨k, hk, hki⟩ := this
    obtain ⟨hr, hc⟩ := a_listed_code_is_reached k hk
    exact ⟨⟨ofCode k, hr⟩, by simp only [hc, hki]⟩
theorem read_at_mark_3_alone_the_reached_states_have_43_causal_states : Nat.card (CausalState reachMove mark3) = 43 := by
  refine a_class_map_that_moves_with_the_steps_and_reads_with_the_reading_with_words_parting_its_classes_counts_the_causal_states reachMove mark3 43 (fun z => classOf clsmark3 (code z.1)) (fun m i => look (tabmark3 m) i)
    (fun i => rdmark3.getD i false) ?_ ?_ ?_ ?_
    (the_listed_words_part_every_two_classes 43 (fun m i => look (tabmark3 m) i) (fun i => rdmark3.getD i false) sepmark3 (by decide +kernel))
  · intro m z
    exact what_holds_at_every_listed_state_holds_at_every_reached_state (fun z => ∀ m, classOf clsmark3 (code (move m z)) = look (tabmark3 m) (classOf clsmark3 (code z)))
      (by decide +kernel) z.1 z.2 m
  · intro z
    exact what_holds_at_every_listed_state_holds_at_every_reached_state (fun z => z.2 3 = rdmark3.getD (classOf clsmark3 (code z)) false) (by decide +kernel) z.1 z.2
  · intro z
    exact what_holds_at_every_listed_state_holds_at_every_reached_state (fun z => classOf clsmark3 (code z) < 43) (by decide +kernel) z.1 z.2
  · intro i hi
    have := List.all_eq_true.1 (show (List.range 43).all (fun i => codes.any fun k => classOf clsmark3 k == i) = true
      by decide +kernel) i (List.mem_range.2 hi)
    simp only [List.any_eq_true, beq_iff_eq] at this
    obtain ⟨k, hk, hki⟩ := this
    obtain ⟨hr, hc⟩ := a_listed_code_is_reached k hk
    exact ⟨⟨ofCode k, hr⟩, by simp only [hc, hki]⟩

theorem gatesCode_injective : Function.Injective gatesCode := by
  intro s t h
  have := congrArg ofCode h
  simp only [gatesCode, the_code_of_a_state_gives_the_state_back, Prod.mk.injEq, true_and] at this
  exact this

theorem read_at_all_eight_marks_every_reached_state_is_its_own_causal_state : Nat.card (CausalState reachMove marksAll) = 118 := by
  rw [← reading_through_a_one_to_one_map_leaves_the_causal_states_as_they_were reachMove marksAll gatesCode gatesCode_injective]
  refine a_class_map_that_moves_with_the_steps_and_reads_with_the_reading_with_words_parting_its_classes_counts_the_causal_states reachMove (gatesCode ∘ marksAll) 118 (fun z => classOf clsall8 (code z.1))
    (fun m i => look (taball8 m) i) (fun i => rdall8.getD i 0) ?_ ?_ ?_ ?_
    (the_listed_words_part_every_two_classes 118 (fun m i => look (taball8 m) i) (fun i => rdall8.getD i 0) sepall8 (by decide +kernel))
  · intro m z
    exact what_holds_at_every_listed_state_holds_at_every_reached_state (fun z => ∀ m, classOf clsall8 (code (move m z)) = look (taball8 m) (classOf clsall8 (code z)))
      (by decide +kernel) z.1 z.2 m
  · intro z
    exact what_holds_at_every_listed_state_holds_at_every_reached_state (fun z => gatesCode z.2 = rdall8.getD (classOf clsall8 (code z)) 0) (by decide +kernel) z.1 z.2
  · intro z
    exact what_holds_at_every_listed_state_holds_at_every_reached_state (fun z => classOf clsall8 (code z) < 118) (by decide +kernel) z.1 z.2
  · intro i hi
    have := List.all_eq_true.1 (show (List.range 118).all (fun i => codes.any fun k => classOf clsall8 k == i) = true
      by decide +kernel) i (List.mem_range.2 hi)
    simp only [List.any_eq_true, beq_iff_eq] at this
    obtain ⟨k, hk, hki⟩ := this
    obtain ⟨hr, hc⟩ := a_listed_code_is_reached k hk
    exact ⟨⟨ofCode k, hr⟩, by simp only [hc, hki]⟩

end APFSib.E4Ring

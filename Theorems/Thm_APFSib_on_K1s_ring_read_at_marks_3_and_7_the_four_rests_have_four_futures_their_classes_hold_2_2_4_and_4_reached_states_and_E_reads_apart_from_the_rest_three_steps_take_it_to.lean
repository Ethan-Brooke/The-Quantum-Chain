/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_on_K1s_ring_read_at_marks_3_and_7_the_four_rests_have_four_futures_their_classes_hold_2_2_4_and_4_reached_states_and_E_reads_apart_from_the_rest_three_steps_take_it_to
title: On K1's ring, read at marks 3 and 7, the four rests have four futures, their classes hold 2, 2, 4 and 4 reached
 states, and E reads apart from the rest three steps take it to
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 09:43 ("continue to push at any remaining limits"). These were computed in
 search/ and listed as not typed.
status: theorems on supplied definitions and checked data. Research under record 196; no count change.
statement: in words.
 1. (one_future_exactly_when_one_class) Under a class map with the hypotheses of the count, two states have one
    future exactly when they are in one class.
 2. (reached_states_have_one_future_at_marks_3_and_7_exactly_when_their_classes_agree)
 3. (the_four_rests_have_four_futures_at_marks_3_and_7) They read apart now (row 527).
 4. (the_class_of_each_rest_at_marks_3_and_7) The reached states with the future of rest 0, 1, 2, 3 number 2, 2,
    4, 4: each rest shares its future with reached states that are not at rest.
 5. (E_reads_apart_from_the_third_rest_now) and (three_steps_take_E_to_the_third_rest): E, one turn of the side
    and one step on from the second rest, reads apart from the third rest, and three steps of the ring take it
    there.
note: What it shows. A rest is not alone in its future: from outside, read at the outputs, a state between rests
 can be indistinguishable from a rest for ever. Checked by decide +kernel on the tables of the definitions file.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTwoMovesAsWiresOfTheModulatorInWordFormTheStatesTheyReachTheRestsAndEAndTheQuarterTurnRingReadAsChainNumbers
import Theorems.Thm_APFSib_on_K1s_ring_118_states_are_reached_from_the_rests_and_read_at_marks_3_and_7_they_have_47_causal_states_at_mark_3_43_and_at_all_eight_marks_118

set_option autoImplicit false

namespace APFSib.Predictor

variable {S A O : Type}

/-- 1. Under a class map with the count's hypotheses, one future is one class. -/
theorem one_future_exactly_when_one_class (step : A → S → S) (read : S → O) (c : S → ℕ) (T : A → ℕ → ℕ)
    (Rd : ℕ → O) (n : ℕ) (hT : ∀ a x, c (step a x) = T a (c x)) (hR : ∀ x, read x = Rd (c x))
    (hlt : ∀ x, c x < n)
    (hsep : ∀ i j, i < n → j < n → i ≠ j → ∃ w : List A, Rd (run T w i) ≠ Rd (run T w j)) (x y : S) :
    SameFuture step read x y ↔ c x = c y := by
  have hrun := a_class_map_carries_runs step c T hT
  constructor
  · intro h
    by_contra hne
    obtain ⟨w, hw⟩ := hsep _ _ (hlt x) (hlt y) hne
    apply hw
    have := h w
    rwa [hR, hR, hrun, hrun] at this
  · intro h w
    rw [hR, hR, hrun, hrun, h]

end APFSib.Predictor

namespace APFSib.E4Ring

open LawsOfForm APFSib.Predictor

theorem the_classes_at_marks_3_and_7_move_with_the_moves : codes.all (fun k => decide (∀ m,
    classOf clsmarks37 (code (move m (ofCode k))) = look (tabmarks37 m) (classOf clsmarks37 (code (ofCode k))))) =
    true := by
  decide +kernel

theorem the_classes_at_marks_3_and_7_read_as_their_states : codes.all (fun k => decide (((ofCode k).2 3,
    (ofCode k).2 7) = rdmarks37.getD (classOf clsmarks37 (code (ofCode k))) (false, false))) = true := by
  decide +kernel

theorem the_classes_at_marks_3_and_7_are_fewer_than_47 :
    codes.all (fun k => decide (classOf clsmarks37 (code (ofCode k)) < 47)) = true := by
  decide +kernel

/-- 2. Reached states have one future at marks 3 and 7 exactly when their classes agree. -/
theorem reached_states_have_one_future_at_marks_3_and_7_exactly_when_their_classes_agree (x y : RSt) :
    SameFuture reachMove marks37 x y ↔ classOf clsmarks37 (code x.1) = classOf clsmarks37 (code y.1) :=
  one_future_exactly_when_one_class reachMove marks37 (fun z => classOf clsmarks37 (code z.1))
    (fun m i => look (tabmarks37 m) i) (fun i => rdmarks37.getD i (false, false)) 47
    (fun m z => what_holds_at_every_listed_state_holds_at_every_reached_state
      (fun z => ∀ m, classOf clsmarks37 (code (move m z)) = look (tabmarks37 m) (classOf clsmarks37 (code z)))
      the_classes_at_marks_3_and_7_move_with_the_moves z.1 z.2 m)
    (fun z => what_holds_at_every_listed_state_holds_at_every_reached_state
      (fun z => (z.2 3, z.2 7) = rdmarks37.getD (classOf clsmarks37 (code z)) (false, false))
      the_classes_at_marks_3_and_7_read_as_their_states z.1 z.2)
    (fun z => what_holds_at_every_listed_state_holds_at_every_reached_state
      (fun z => classOf clsmarks37 (code z) < 47) the_classes_at_marks_3_and_7_are_fewer_than_47 z.1 z.2)
    (the_listed_words_part_every_two_classes 47 _ _ _ the_words_at_marks_3_and_7_part_every_two_classes) x y

/-- 3. The four rests have four futures at marks 3 and 7. -/
theorem the_four_rests_have_four_futures_at_marks_3_and_7 (i j : Fin 4) (h : i ≠ j) :
    ¬ SameFuture reachMove marks37 (restR i) (restR j) := by
  intro hs
  have key : ∀ i j : Fin 4, i ≠ j → marks37 (restR i) ≠ marks37 (restR j) := by decide +kernel
  exact key i j h (hs [])

theorem the_code_of_each_rest (j : Fin 4) : code (rest j) = restCode j := by
  revert j; decide +kernel

/-- 4. The reached states with the future of each rest number 2, 2, 4 and 4. -/
theorem the_class_of_each_rest_at_marks_3_and_7 (j : Fin 4) :
    Nat.card {z : RSt // SameFuture reachMove marks37 z (restR j)} = [2, 2, 4, 4].getD j.val 0 := by
  have hiff := reached_states_have_one_future_at_marks_3_and_7_exactly_when_their_classes_agree
  have hr : classOf clsmarks37 (code (restR j).1) = classOf clsmarks37 (restCode j) := by
    show classOf clsmarks37 (code (rest j)) = _
    rw [the_code_of_each_rest]
  let s : Finset ℕ := codes.toFinset.filter (fun k => classOf clsmarks37 k = classOf clsmarks37 (restCode j))
  let e : {z : RSt // SameFuture reachMove marks37 z (restR j)} ≃ {k // k ∈ s} :=
    { toFun := fun z => ⟨code z.1.1, Finset.mem_filter.2 ⟨List.mem_toFinset.2 (a_reached_state_is_listed z.1.2),
          ((hiff z.1 (restR j)).1 z.2).trans hr⟩⟩
      invFun := fun k =>
        ⟨⟨ofCode k.1, (a_listed_code_is_reached k.1 (List.mem_toFinset.1 (Finset.mem_filter.1 k.2).1)).1⟩,
          (hiff _ _).2 (by
            show classOf clsmarks37 (code (ofCode k.1)) = classOf clsmarks37 (code (restR j).1)
            rw [(a_listed_code_is_reached k.1 (List.mem_toFinset.1 (Finset.mem_filter.1 k.2).1)).2, hr]
            exact (Finset.mem_filter.1 k.2).2)⟩
      left_inv := fun z => Subtype.ext (Subtype.ext (the_code_of_a_state_gives_the_state_back z.1.1))
      right_inv := fun k => Subtype.ext
        (a_listed_code_is_reached k.1 (List.mem_toFinset.1 (Finset.mem_filter.1 k.2).1)).2 }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  revert j
  decide +kernel

/-- 5. E reads apart from the third rest now, and three steps of the ring take it there. -/
theorem E_reads_apart_from_the_third_rest_now : marks37 stateE ≠ marks37 (restR 2) := by
  decide +kernel

theorem three_steps_take_E_to_the_third_rest : run reachMove [true, true, true] stateE = restR 2 := by
  apply Subtype.ext
  show run move [true, true, true] (move true (move false (rest 1))) = rest 2
  decide +kernel

end APFSib.E4Ring

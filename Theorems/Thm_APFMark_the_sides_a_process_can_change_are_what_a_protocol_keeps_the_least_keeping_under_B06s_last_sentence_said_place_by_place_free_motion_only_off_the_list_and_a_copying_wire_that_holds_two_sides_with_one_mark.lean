/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_the_sides_a_process_can_change_are_what_a_protocol_keeps_the_least_keeping_under_B06s_last_sentence_said_place_by_place_free_motion_only_off_the_list_and_a_copying_wire_that_holds_two_sides_with_one_mark
title: In the world of several places: the sides a protocol can change are exactly the records it keeps; for a process that works place by place they are where it leaves a mark or takes one away; they are the least keeping that meets B06's last sentence said place by place; the exchange of two places leaves no mark and changes two sides; with every place on the list nothing that keeps no record moves anything, and with a list a quarter turn of two places off it keeps no record on it; and a copying wire holds two sides against each crossing while leaving one mark
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 07:28 Pacific time ("Yes, let’s keep going and bring as much of
 our other work in here as we can - keep an eye on the inputs, I want to know if some branch of our tree
 is not well defined. Also look for opportunities to prove a definition from existing machinery."). A
 direction. No ruling.
 CONSULTED FIRST. FOUNDATION_INPUTS revision 2026-11-20.2, B06: "A process that keeps no record changes
 nothing that is recorded.", its recorded terms ("Changes nothing that is recorded: every distinction of
 the context reads after the process as it read before it.") and its recorded scope ("Nothing is said
 of a process that keeps a record"); and, recorded there as open, "What each fragment of a process
 keeps". Thm_APFMark_the_world_of_several_places_meets_the_declared_forms_... (pass 197) for what a
 protocol keeps. Thm_APFMark_a_step_with_no_mark_... (pass 191). The hop and the crossing of passes 198
 and 199. The wires of this pass.
status: every theorem is said of SUPPLIED data. "The sides a process can change" is a TYPING CHOICE of
 this seat for the records a process keeps and is not ruled. The sentence "said place by place" (a
 process that does not keep the record of a place does not change the side there) says MORE than the
 input sentence, whose recorded scope is a process that keeps no record at all; it is a reading of this
 seat and is not ruled. A list of recorded places is supplied here and the declared forms were NOT
 checked of a world with such a list. A wire is not a protocol here. Nothing here follows from the
 declared forms.
statement: PART 1. What a protocol can change is what it keeps; what a process that works place by
 place can change; what a hop can change; what a crossing can change. PART 2. What can change no side
 changes no reading; any keeping that meets the sentence place by place has every side that can change;
 to hold a marked side against the crossing is to be able to change it; given nothing the exchange wire
 leaves nothing; what the exchange wire can change. PART 3. With every place listed, what keeps no
 record on the list changes no side; a hold wire that leaves the listed places keeps no record on the
 list; so does the quarter turn of two places off the list; with only the side listed, steps of the
 ring wire keep no record on the list and a knock keeps the record of the side and no other. PART 4.
 The copying wire: what it leaves; given nothing, a mark at one place only; it holds both sides against
 each crossing; it can change the side at the place where it leaves no mark.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Theorems.Thm_APFMark_places_that_read_one_another_every_hold_step_of_K1_is_drawn_by_a_wire_the_quarter_turn_comes_round_in_four_on_every_row_and_Spencer_Browns_knock_is_a_crossing_and_four_steps_of_one_wire
import Theorems.Thm_APFMark_turning_a_mark_over_between_its_two_own_places_is_a_hop_to_and_fro_keeps_two_records_and_hops_to_fresh_places_take_a_record_each_and_are_capped_by_the_places
import Theorems.Thm_APFMark_a_step_with_no_mark_changes_no_value_the_least_marks_for_a_value_are_at_the_simple_expression_and_erasing_takes_two_marks

set_option autoImplicit false
namespace APFMark.Places

open LawsOfForm

/-! ## Part 1. What protocols and processes that work place by place can change -/

/-- What a protocol can change is exactly what it keeps. -/
theorem what_a_protocol_can_change_is_what_it_keeps (g : Nat) (p : Pr g) :
    canChange g (runProc g p.val) = ↑(kept g p) := by
  ext i
  constructor
  · rintro ⟨x, hx⟩
    by_contra hk
    exact hx (where_a_protocol_keeps_no_record_it_changes_no_value g p i
      (fun h => hk (Finset.mem_coe.mpr h)) (x i))
  · intro hk
    refine ⟨fun _ => Form.blank, ?_⟩
    show value (fill (p.val i) Form.blank) ≠ value Form.blank
    rw [where_a_protocol_keeps_a_record_it_leaves_marked_whatever_it_is_given g p i
      (Finset.mem_coe.mp hk)]
    decide

/-- A process that works place by place can change the side at a place exactly when it leaves a mark
there when given nothing, or takes a mark away there. -/
theorem what_a_process_that_works_place_by_place_can_change (g : Nat) (c : Proc g)
    (i : Fin (g + 1)) :
    i ∈ canChange g (runProc g c) ↔
      i ∈ leavesMarkAt g c ∨ value (fill (c i) marked) = false := by
  constructor
  · rintro ⟨x, hx⟩
    have hx' : value (fill (c i) (x i)) ≠ value (x i) := hx
    cases hv : value (x i)
    · left
      have e := APFMark.what_a_hole_makes_of_an_arrangement_goes_by_its_value (c i) (x i)
        Form.blank hv
      rw [hv, e] at hx'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      cases h : value (fill (c i) Form.blank)
      · exact absurd h hx'
      · rfl
    · right
      have e := APFMark.what_a_hole_makes_of_an_arrangement_goes_by_its_value (c i) (x i)
        marked hv
      rw [hv, e] at hx'
      cases h : value (fill (c i) marked)
      · rfl
      · exact absurd h hx'
  · rintro (h | h)
    · refine ⟨fun _ => Form.blank, ?_⟩
      show value (fill (c i) Form.blank) ≠ value Form.blank
      rw [(Finset.mem_filter.mp h).2]
      decide
    · refine ⟨fun _ => marked, ?_⟩
      show value (fill (c i) marked) ≠ value marked
      rw [h]
      decide

/-- A hop can change the sides at its two places and at no other. So the records of a hop as typed at
pass 199 are the sides it can change. -/
theorem what_a_hop_can_change (g : Nat) (i k : Fin (g + 1)) :
    canChange g (runProc g (hop g i k)) = {i, k} := by
  ext j
  constructor
  · rintro ⟨x, hx⟩
    by_contra h
    have hji : j ≠ i := fun e => h (Set.mem_insert_iff.mpr (Or.inl e))
    have hjk : j ≠ k :=
      fun e => h (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr e)))
    rw [what_a_hop_makes_at_any_other_place g i k j hji hjk] at hx
    exact hx rfl
  · intro h
    by_cases hji : j = i
    · refine ⟨fun _ => Form.blank, ?_⟩
      rw [hji]
      show value (runProc g (hop g i k) (fun _ => Form.blank) i) ≠ value Form.blank
      rw [what_a_hop_makes_at_its_first_place]
      decide
    · have hjk : j = k := by
        rcases Set.mem_insert_iff.mp h with h1 | h1
        · exact absurd h1 hji
        · exact Set.mem_singleton_iff.mp h1
      refine ⟨fun _ => Form.blank, ?_⟩
      rw [hjk]
      show value (runProc g (hop g i k) (fun _ => Form.blank) k) ≠ value Form.blank
      rw [what_a_hop_makes_at_its_second_place g i k (fun e => hji (hjk.trans e))]
      decide

/-- A crossing can change the side at its place and at no other. Under the sentence said place by
place, a crossing is not free. -/
theorem what_a_crossing_can_change (g : Nat) (i : Fin (g + 1)) :
    canChange g (crossAt g i) = {i} := by
  ext j
  constructor
  · rintro ⟨x, hx⟩
    by_contra h
    have hji : j ≠ i := fun e => h (Set.mem_singleton_iff.mpr e)
    have e : crossAt g i x j = x j := by
      show (if j = i then Form.cross (x j) else x j) = x j
      rw [if_neg hji]
    rw [e] at hx
    exact hx rfl
  · intro h
    have hji : j = i := Set.mem_singleton_iff.mp h
    refine ⟨fun _ => Form.blank, ?_⟩
    rw [hji, the_crossing_at_a_place_turns_its_side_over]
    show (!(value Form.blank)) ≠ value Form.blank
    decide

/-! ## Part 2. B06's last sentence -/

/-- A way of redrawing rows that can change no side changes no reading: with the sides a process can
change taken as the records it keeps, "A process that keeps no record changes nothing that is recorded"
holds of every process. -/
theorem a_way_of_redrawing_rows_that_can_change_no_side_changes_no_reading (g : Nat)
    (f : Row g → Row g) (h : canChange g f = ∅) (x : Row g) (d : Dist g) :
    reads g d (f x) = reads g d x := by
  have e := a_distinction_reads_the_value_at_its_place g d
  have e1 : reads g d (f x) = value (f x (placeOf g d)) := congrFun e _
  have e2 : reads g d x = value (x (placeOf g d)) := congrFun e _
  rw [e1, e2]
  by_contra hne
  have hm : placeOf g d ∈ canChange g f := ⟨x, hne⟩
  rw [h] at hm
  exact (Set.mem_empty_iff_false _).mp hm

/-- Any keeping that meets the sentence said place by place has every side that can change: the sides a
process can change are the least such keeping. -/
theorem any_keeping_that_meets_the_sentence_place_by_place_has_every_side_that_can_change
    (g : Nat) (f : Row g → Row g) (K : Set (Fin (g + 1)))
    (h : ∀ i, i ∉ K → ∀ x, value (f x i) = value (x i)) : canChange g f ⊆ K := by
  rintro i ⟨x, hx⟩
  by_contra hi
  exact hx (h i hi x)

/-- To hold a marked side against the crossing is to be able to change it: with the sides a process
can change taken as its records, holding takes the record, of every way of redrawing rows. -/
theorem to_hold_a_marked_side_against_the_crossing_is_to_be_able_to_change_it (g : Nat)
    (f : Row g → Row g) (i : Fin (g + 1)) (x : Row g) (hx : value (x i) = true)
    (hhold : value (f (crossAt g i x) i) = value (x i)) : i ∈ canChange g f := by
  refine ⟨crossAt g i x, ?_⟩
  rw [hhold, the_crossing_at_a_place_turns_its_side_over, hx]
  decide

/-- Given nothing, the wire that exchanges two places leaves nothing. -/
theorem given_nothing_the_exchange_wire_leaves_nothing (g : Nat) (i k : Fin (g + 1)) :
    runWire g (swapWire g i k) (fun _ => Form.blank) = fun _ => Form.blank := by
  funext j
  exact what_the_exchange_wire_draws g i k _ j

/-- The wire that exchanges two places can change the sides at both. So with "the marks left when
given nothing" as the records of a process, the exchange keeps no record and changes what is recorded;
with the sides it can change as its records, it keeps two. -/
theorem what_the_exchange_wire_can_change (g : Nat) (i k : Fin (g + 1)) (hne : i ≠ k) :
    canChange g (runWire g (swapWire g i k)) = {i, k} := by
  ext j
  constructor
  · rintro ⟨x, hx⟩
    by_contra h
    have hji : j ≠ i := fun e => h (Set.mem_insert_iff.mpr (Or.inl e))
    have hjk : j ≠ k :=
      fun e => h (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr e)))
    rw [what_the_exchange_wire_draws, Equiv.swap_apply_of_ne_of_ne hji hjk] at hx
    exact hx rfl
  · intro h
    rcases Set.mem_insert_iff.mp h with h1 | h1
    · refine ⟨single g k, ?_⟩
      rw [h1, what_the_exchange_wire_draws, Equiv.swap_apply_left]
      show value (if k = k then marked else Form.blank) ≠
        value (if i = k then marked else Form.blank)
      rw [if_pos rfl, if_neg hne]
      decide
    · have h2 : j = k := Set.mem_singleton_iff.mp h1
      refine ⟨single g i, ?_⟩
      rw [h2, what_the_exchange_wire_draws, Equiv.swap_apply_right]
      show value (if i = i then marked else Form.blank) ≠
        value (if k = i then marked else Form.blank)
      rw [if_pos rfl, if_neg (fun e => hne e.symm)]
      decide

/-! ## Part 3. A list of recorded places -/

/-- With every place on the list, what keeps no record on the list changes no side: in the world as
built at passes 196 to 199, where every place is a distinction of the context, nothing that keeps no
record moves anything. -/
theorem with_every_place_listed_what_keeps_no_record_on_the_list_changes_no_side (g : Nat)
    (f : Row g → Row g) (h : recordsOn g Set.univ f = ∅) (x : Row g) (i : Fin (g + 1)) :
    value (f x i) = value (x i) := by
  by_contra hne
  have hm : i ∈ recordsOn g Set.univ f := ⟨⟨x, hne⟩, Set.mem_univ i⟩
  rw [h] at hm
  exact (Set.mem_empty_iff_false _).mp hm

/-- A hold wire that neither moves nor crosses a listed place keeps no record on the list. -/
theorem a_hold_wire_that_leaves_the_listed_places_keeps_no_record_on_the_list (g : Nat)
    (L : Set (Fin (g + 1))) (f : Fin (g + 1) → Bool) (sigma : Fin (g + 1) ≃ Fin (g + 1))
    (hL : ∀ j, j ∈ L → f j = false ∧ sigma j = j) :
    recordsOn g L (runWire g (holdWire g f sigma)) = ∅ := by
  ext j
  constructor
  · rintro ⟨⟨x, hx⟩, hj⟩
    obtain ⟨hf, hs⟩ := hL j hj
    have e : runWire g (holdWire g f sigma) x j = x j := by
      show drawOn g x (if f j then Expr.cross (.var (sigma j).val) else .var (sigma j).val) = x j
      rw [hf, hs]
      exact a_place_drawn_on_a_row_is_what_the_row_has_there g x j
    rw [e] at hx
    exact hx rfl
  · intro h
    exact absurd h (Set.notMem_empty j)

/-- The quarter turn of two places off the list keeps no record on the list. By the wire theorems of
this pass it comes round in four on every row and in no fewer. -/
theorem the_quarter_turn_of_two_places_off_the_list_keeps_no_record_on_the_list (g : Nat)
    (L : Set (Fin (g + 1))) (i k : Fin (g + 1)) (hi : i ∉ L) (hk : k ∉ L) :
    recordsOn g L (runWire g (quarterWire g i k)) = ∅ :=
  a_hold_wire_that_leaves_the_listed_places_keeps_no_record_on_the_list g L _ _ (fun j hj => by
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    have hjk : j ≠ k := fun e => hk (e ▸ hj)
    exact ⟨Function.update_of_ne hji _ _, Equiv.swap_apply_of_ne_of_ne hji hjk⟩)

/-- With only the side on the list, any number of steps of the ring wire keep no record on the list. -/
theorem with_only_the_side_listed_steps_of_the_ring_wire_keep_no_record_on_the_list (n : Nat) :
    recordsOn 8 {0} ((runWire 8 ringWire)^[n]) = ∅ := by
  ext j
  constructor
  · rintro ⟨⟨x, hx⟩, hj⟩
    have hj0 : j = 0 := Set.mem_singleton_iff.mp hj
    rw [hj0, any_number_of_steps_of_the_ring_wire_leave_the_side] at hx
    exact hx rfl
  · intro h
    exact absurd h (Set.notMem_empty j)

/-- With only the side on the list, a knock keeps the record of the side and no other. -/
theorem with_only_the_side_listed_a_knock_keeps_the_record_of_the_side_and_no_other :
    recordsOn 8 {0} knockDrawn = {0} := by
  ext j
  constructor
  · rintro ⟨_, hj⟩
    exact hj
  · intro hj
    have hj0 : j = 0 := Set.mem_singleton_iff.mp hj
    refine ⟨⟨fun _ => Form.blank, ?_⟩, hj⟩
    rw [hj0]
    decide

/-! ## Part 4. A wire that copies -/

/-- What the copying wire leaves: a mark at place 0, and at place 1 a mark when either place had
one. -/
theorem what_the_copying_wire_leaves (x : Row 1) :
    value (runWire 1 copyWire x 0) = true ∧
      value (runWire 1 copyWire x 1) = (value (x 0) || value (x 1)) := ⟨rfl, rfl⟩

/-- Given nothing, the copying wire leaves a mark at one place only. -/
theorem given_nothing_the_copying_wire_leaves_a_mark_at_one_place_only :
    value (runWire 1 copyWire (fun _ => Form.blank) 0) = true ∧
      value (runWire 1 copyWire (fun _ => Form.blank) 1) = false := ⟨rfl, rfl⟩

/-- The copying wire holds both sides against each crossing: from a row marked at both places, struck
at either, it leaves both marked. -/
theorem the_copying_wire_holds_both_sides_against_each_crossing (x : Row 1)
    (h0 : value (x 0) = true) (h1 : value (x 1) = true) (i : Fin 2) :
    value (runWire 1 copyWire (crossAt 1 i x) 0) = true ∧
      value (runWire 1 copyWire (crossAt 1 i x) 1) = true := by
  refine ⟨rfl, ?_⟩
  rw [(what_the_copying_wire_leaves (crossAt 1 i x)).2]
  fin_cases i
  · have e : value (crossAt 1 0 x 1) = value (x 1) := rfl
    show (value (crossAt 1 0 x 0) || value (crossAt 1 0 x 1)) = true
    rw [e, h1, Bool.or_true]
  · have e : value (crossAt 1 1 x 0) = value (x 0) := rfl
    show (value (crossAt 1 1 x 0) || value (crossAt 1 1 x 1)) = true
    rw [e, h0, Bool.true_or]

/-- The copying wire can change the side at the place where it leaves no mark. So with the marks left
when given nothing as its records it holds two sides with one record, and with the sides it can change
as its records it keeps two. -/
theorem the_copying_wire_can_change_the_side_where_it_leaves_no_mark :
    (1 : Fin 2) ∈ canChange 1 (runWire 1 copyWire) := ⟨single 1 0, by decide⟩

end APFMark.Places

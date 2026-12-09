/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_turning_a_mark_over_between_its_two_own_places_is_a_hop_to_and_fro_keeps_two_records_and_hops_to_fresh_places_take_a_record_each_and_are_capped_by_the_places
title: In the world of several places: turning a mark over between its two own places is a hop and the hop back turns it back; to and fro keeps two records whatever the number of hops; no bill fixed by which places are marked charges both the hop there and the hop back; a mark carried to places not visited before takes one new record each hop after the first, and such hops are capped by the places of the context; and a reading protocol of the world of 2026-11-20 keeps as many records as the protocol of the places of its sides
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 07:00 Pacific time ("Yes, do that and let’s pull as much of our
 previous work into the world as we can on this pass…"), given to this seat's question "Shall I tie the
 hop to the two sides of one mark next, so that recorded turns can be counted?" A direction. No ruling.
 CONSULTED FIRST. Thm_APFMark_in_the_world_of_several_places_to_hold_a_side_against_the_crossing_...
 (pass 198) for the hop. Thm_APFPaper1_Records_turns_that_each_take_a_new_record_... (pass 194) for the
 count of turns that each take a new record, used in Part 4. Thm_APFMark_a_standing_mark_holds_a_side_...
 (pass 193) for: a bill fixed by the state cannot charge every step of a run that returns, used in
 Part 3. Thm_APFPaper6_the_mark_world_meets_the_eight_declared_forms (2026-11-20) for what a reading
 protocol of that world keeps, used in Part 5. Thm_APFMark_the_world_of_several_places_meets_the_
 declared_forms_... (pass 197) for what the protocol of a set of places keeps.
status: every theorem is said of SUPPLIED data and of TYPING CHOICES of this seat that are not ruled:
 that a mark of two sides is two places with one of them marked; that turning it over is a hop; that
 the records of a run of hops are the places where some hop of it leaves a mark when given nothing,
 each counted once. A hop is a process and not a protocol (pass 198), and the declared forms were
 checked of protocols only. Nothing here follows from the declared forms.
statement: PART 1. What a hop makes at its first place, at its second place and at any other; what a hop
 leaves when given nothing. PART 2. A hop between a mark's two own places turns it over; the hop back
 turns it back; there and back every place reads as it did; to and fro the mark is on the side of the
 place the path is at, after every number of hops. PART 3. A place is a record of a travel exactly when
 it is visited; to and fro keeps two records whatever the number of hops; no bill fixed by which places
 are marked charges both the hop there and the hop back. PART 4. Carried along places not visited
 before, the mark is at the last place; the records are as many as the places visited; each hop after
 the first takes a new record; such hops are no more than the places of the context less two. PART 5. A
 reading protocol of the world of 2026-11-20 keeps as many records as the protocol of the places of its
 sides keeps in a context of two places. A count only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_AMarksTwoOwnPlacesItsTravelAndTheRecordsOfItsHops
import Theorems.Thm_APFMark_in_the_world_of_several_places_to_hold_a_side_against_the_crossing_is_to_keep_its_record_the_wave_runs_without_end_at_one_bill_and_a_hop_moves_a_mark_from_one_place_to_another
import Theorems.Thm_APFPaper1_Records_turns_that_each_take_a_new_record_are_no_more_than_the_records_still_to_be_had
import Theorems.Thm_APFMark_a_standing_mark_holds_a_side_against_every_run_of_steps_inside_it_a_step_acts_on_the_two_values_in_one_of_four_ways_and_a_bill_fixed_by_the_state_cannot_charge_every_step_of_a_run_that_returns
import Theorems.Thm_APFPaper6_the_mark_world_meets_the_eight_declared_forms
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
namespace APFMark.Places

open LawsOfForm
open APFMark.OnePlace (setBeside)

/-! ## Part 1. What a hop makes -/

/-- At its first place a hop crosses what is there. -/
theorem what_a_hop_makes_at_its_first_place (g : Nat) (i k : Fin (g + 1)) (x : Row g) :
    runProc g (hop g i k) x i = Form.cross (x i) := by
  show fill (if i = i then Hole.under Hole.here
    else if i = k then setBeside marked else Hole.here) (x i) = _
  rw [if_pos rfl]
  rfl

/-- At its second place a hop sets a mark beside what is there. -/
theorem what_a_hop_makes_at_its_second_place (g : Nat) (i k : Fin (g + 1)) (hki : k ≠ i)
    (x : Row g) : runProc g (hop g i k) x k = Form.beside marked (x k) := by
  show fill (if k = i then Hole.under Hole.here
    else if k = k then setBeside marked else Hole.here) (x k) = _
  rw [if_neg hki, if_pos rfl]
  rfl

/-- At any other place a hop leaves what is there. -/
theorem what_a_hop_makes_at_any_other_place (g : Nat) (i k j : Fin (g + 1)) (hji : j ≠ i)
    (hjk : j ≠ k) (x : Row g) : runProc g (hop g i k) x j = x j := by
  show fill (if j = i then Hole.under Hole.here
    else if j = k then setBeside marked else Hole.here) (x j) = _
  rw [if_neg hji, if_neg hjk]
  rfl

/-- Given nothing, a hop leaves a mark at its two places and at no other. -/
theorem what_a_hop_leaves_when_given_nothing (g : Nat) (i k : Fin (g + 1)) :
    leavesMarkAt g (hop g i k) = {i, k} := by
  ext j
  rw [leavesMarkAt, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    exact (given_nothing_a_hop_leaves_a_mark_at_its_two_places_and_at_no_other g i k j).mp h.2
  · intro h
    exact ⟨Finset.mem_univ j,
      (given_nothing_a_hop_leaves_a_mark_at_its_two_places_and_at_no_other g i k j).mpr h⟩

/-! ## Part 2. Turning a mark over between its two own places -/

/-- A hop between a mark's two own places turns it over. -/
theorem a_hop_between_a_marks_two_own_places_turns_it_over (g : Nat) (a b : Fin (g + 1))
    (hab : a ≠ b) (x : Row g) (h : onSide g a b x) : onSide g b a (runProc g (hop g a b) x) := by
  constructor
  · rw [what_a_hop_makes_at_its_second_place g a b (fun e => hab e.symm) x]
    rfl
  · rw [what_a_hop_makes_at_its_first_place g a b x]
    show (!(value (x a))) = false
    rw [h.1]
    rfl

/-- The hop back turns it back. -/
theorem the_hop_back_between_a_marks_two_own_places_turns_it_back (g : Nat) (a b : Fin (g + 1))
    (hab : a ≠ b) (x : Row g) (h : onSide g a b x) :
    onSide g a b (runProc g (hop g b a) (runProc g (hop g a b) x)) :=
  a_hop_between_a_marks_two_own_places_turns_it_over g b a (fun e => hab e.symm) _
    (a_hop_between_a_marks_two_own_places_turns_it_over g a b hab x h)

/-- There and back, every place reads as it did. -/
theorem there_and_back_between_a_marks_two_own_places_every_place_reads_as_it_did (g : Nat)
    (a b : Fin (g + 1)) (hab : a ≠ b) (x : Row g) (h : onSide g a b x) (j : Fin (g + 1)) :
    value (runProc g (hop g b a) (runProc g (hop g a b) x) j) = value (x j) := by
  have h2 := the_hop_back_between_a_marks_two_own_places_turns_it_back g a b hab x h
  by_cases hja : j = a
  · rw [hja, h2.1, h.1]
  · by_cases hjb : j = b
    · rw [hjb, h2.2, h.2]
    · rw [what_a_hop_makes_at_any_other_place g b a j hjb hja,
        what_a_hop_makes_at_any_other_place g a b j hja hjb]

/-- The path to and fro is where it was two hops before. -/
theorem to_and_fro_is_where_it_was_two_hops_before (g : Nat) (a b : Fin (g + 1)) (n : Nat) :
    toAndFro g a b (n + 2) = toAndFro g a b n := by
  show (if (n + 2) % 2 = 0 then a else b) = (if n % 2 = 0 then a else b)
  rw [Nat.add_mod_right]

/-- The path to and fro between two different places is never where it goes next. -/
theorem to_and_fro_is_never_where_it_goes_next (g : Nat) (a b : Fin (g + 1)) (hab : a ≠ b)
    (n : Nat) : toAndFro g a b n ≠ toAndFro g a b (n + 1) := by
  by_cases h : n % 2 = 0
  · have e1 : toAndFro g a b n = a := if_pos h
    have e2 : toAndFro g a b (n + 1) = b := if_neg (by omega)
    rw [e1, e2]
    exact hab
  · have e1 : toAndFro g a b n = b := if_neg h
    have e2 : toAndFro g a b (n + 1) = a := if_pos (by omega)
    rw [e1, e2]
    exact fun e => hab e.symm

/-- To and fro between its two own places, after every number of hops the mark is on the side of the
place the path is at. -/
theorem to_and_fro_the_mark_is_on_the_side_of_the_place_the_path_is_at (g : Nat)
    (a b : Fin (g + 1)) (hab : a ≠ b) (x : Row g) (h : onSide g a b x) (n : Nat) :
    onSide g (toAndFro g a b n) (toAndFro g a b (n + 1)) (travel g (toAndFro g a b) x n) := by
  induction n with
  | zero =>
    have e1 : toAndFro g a b 0 = a := if_pos rfl
    have e2 : toAndFro g a b (0 + 1) = b := if_neg (by decide)
    rw [e1, e2]
    exact h
  | succ n ih =>
    have h1 := a_hop_between_a_marks_two_own_places_turns_it_over g (toAndFro g a b n)
      (toAndFro g a b (n + 1)) (to_and_fro_is_never_where_it_goes_next g a b hab n) _ ih
    rw [to_and_fro_is_where_it_was_two_hops_before g a b n]
    exact h1

/-- So after an even number of hops the mark is on its first side, and after an odd number on its
other side: turning over is period two. -/
theorem to_and_fro_the_mark_is_on_its_first_side_at_even_hops_and_its_other_side_at_odd_hops
    (g : Nat) (a b : Fin (g + 1)) (hab : a ≠ b) (x : Row g) (h : onSide g a b x) (j : Nat) :
    onSide g a b (travel g (toAndFro g a b) x (2 * j)) ∧
      onSide g b a (travel g (toAndFro g a b) x (2 * j + 1)) := by
  have h1 := to_and_fro_the_mark_is_on_the_side_of_the_place_the_path_is_at g a b hab x h (2 * j)
  have h2 := to_and_fro_the_mark_is_on_the_side_of_the_place_the_path_is_at g a b hab x h
    (2 * j + 1)
  have e0 : toAndFro g a b (2 * j) = a := if_pos (by omega)
  have e1 : toAndFro g a b (2 * j + 1) = b := if_neg (by omega)
  have e2 : toAndFro g a b (2 * j + 1 + 1) = a := if_pos (by omega)
  rw [e0, e1] at h1
  rw [e1, e2] at h2
  exact ⟨h1, h2⟩

/-! ## Part 3. The records of a run of hops -/

/-- A place is a record of a travel exactly when it is visited. -/
theorem a_place_is_a_record_of_a_travel_exactly_when_it_is_visited (g : Nat)
    (p : Nat → Fin (g + 1)) (j : Nat) (k : Fin (g + 1)) :
    k ∈ recordsOfTravel g p (j + 1) ↔ ∃ m, m ≤ j + 1 ∧ p m = k := by
  induction j with
  | zero =>
    show k ∈ (∅ : Finset (Fin (g + 1))) ∪ leavesMarkAt g (hop g (p 0) (p (0 + 1))) ↔ _
    rw [what_a_hop_leaves_when_given_nothing, Finset.empty_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact ⟨0, Nat.zero_le _, h.symm⟩
      · exact ⟨0 + 1, Nat.le_refl _, h.symm⟩
    · rintro ⟨m, hm, e⟩
      by_cases h : m = 0
      · subst h
        exact Or.inl e.symm
      · have h1 : m = 0 + 1 := by omega
        subst h1
        exact Or.inr e.symm
  | succ j ih =>
    show k ∈ recordsOfTravel g p (j + 1) ∪
      leavesMarkAt g (hop g (p (j + 1)) (p (j + 1 + 1))) ↔ _
    rw [Finset.mem_union, ih, what_a_hop_leaves_when_given_nothing, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (⟨m, hm, e⟩ | h | h)
      · exact ⟨m, by omega, e⟩
      · exact ⟨j + 1, by omega, h.symm⟩
      · exact ⟨j + 1 + 1, Nat.le_refl _, h.symm⟩
    · rintro ⟨m, hm, e⟩
      by_cases h : m ≤ j + 1
      · exact Or.inl ⟨m, h, e⟩
      · have h1 : m = j + 1 + 1 := by omega
        subst h1
        exact Or.inr (Or.inr e.symm)

/-- To and fro between a mark's two own places keeps two records, whatever the number of hops. -/
theorem to_and_fro_keeps_two_records_whatever_the_number_of_hops (g : Nat) (a b : Fin (g + 1))
    (hab : a ≠ b) (j : Nat) :
    recordsOfTravel g (toAndFro g a b) (j + 1) = {a, b} ∧
      (recordsOfTravel g (toAndFro g a b) (j + 1)).card = 2 := by
  have e : recordsOfTravel g (toAndFro g a b) (j + 1) = {a, b} := by
    ext k
    rw [a_place_is_a_record_of_a_travel_exactly_when_it_is_visited, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨m, _, e⟩
      by_cases h : m % 2 = 0
      · have e1 : toAndFro g a b m = a := if_pos h
        exact Or.inl (e.symm.trans e1)
      · have e1 : toAndFro g a b m = b := if_neg h
        exact Or.inr (e.symm.trans e1)
    · rintro (h | h)
      · exact ⟨0, Nat.zero_le _, (if_pos rfl : toAndFro g a b 0 = a).trans h.symm⟩
      · exact ⟨1, by omega, (if_neg (by decide) : toAndFro g a b 1 = b).trans h.symm⟩
  exact ⟨e, by rw [e]; exact Finset.card_pair hab⟩

/-- No bill fixed by which places are marked charges both the hop there and the hop back. The run
returns, and pass 193's theorem on runs that return is used. -/
theorem no_bill_fixed_by_which_places_are_marked_charges_both_the_hop_there_and_the_hop_back
    (g : Nat) (a b : Fin (g + 1)) (hab : a ≠ b) (x : Row g) (h : onSide g a b x)
    (bill : (Fin (g + 1) → Bool) → Int) :
    ¬ (bill (fun j => value (x j)) + 1 ≤ bill (fun j => value (runProc g (hop g a b) x j)) ∧
      bill (fun j => value (runProc g (hop g a b) x j)) + 1 ≤
        bill (fun j => value (runProc g (hop g b a) (runProc g (hop g a b) x) j))) := by
  rintro ⟨h1, h2⟩
  have hback : (fun j => value (runProc g (hop g b a) (runProc g (hop g a b) x) j)) =
      fun j => value (x j) :=
    funext (there_and_back_between_a_marks_two_own_places_every_place_reads_as_it_did g a b hab x h)
  have key := APFMark.a_bill_fixed_by_the_state_cannot_charge_every_step_of_a_run_that_returns bill
    (fun n : Nat => match n with
      | 0 => fun j => value (x j)
      | 1 => fun j => value (runProc g (hop g a b) x j)
      | _ + 2 => fun j => value (runProc g (hop g b a) (runProc g (hop g a b) x) j)) 2
    (by
      intro i hi
      match i, hi with
      | 0, _ => exact h1
      | 1, _ => exact h2
      | k + 2, hk => exact absurd hk (by omega))
    hback
  exact absurd key (by decide)

/-! ## Part 4. A mark carried to places not visited before -/

/-- Carried along places not visited before, the mark is at the last place and every other carried
place is as it was. -/
theorem carried_along_places_not_visited_before_the_mark_is_at_the_last_place (g : Nat)
    (H : Finset (Fin (g + 1))) (p : Nat → Fin (g + 1)) (n : Nat) (hp0 : p 0 ∈ H)
    (hfresh : ∀ m, 1 ≤ m → m ≤ n → p m ∉ H)
    (hinj : ∀ m m', m ≤ n → m' ≤ n → p m = p m' → m = m') (x : Row g) (hx : heldAt g H x) :
    ∀ j, j ≤ n → heldAt g (insert (p j) (H.erase (p 0))) (travel g p x j) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [Finset.insert_erase hp0]
    exact hx
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have hnotin : p j ∉ H.erase (p 0) := by
      intro hm
      by_cases h0 : j = 0
      · rw [h0] at hm
        exact absurd rfl (Finset.ne_of_mem_erase hm)
      · exact hfresh j (by omega) (by omega) (Finset.mem_of_mem_erase hm)
    have hk : p (j + 1) ∉ insert (p j) (H.erase (p 0)) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h2 | h2
      · have := hinj (j + 1) j hj (by omega) h2
        omega
      · exact hfresh (j + 1) (by omega) hj (Finset.mem_of_mem_erase h2)
    have h3 := a_hop_moves_the_mark_from_one_place_to_another g (insert (p j) (H.erase (p 0)))
      (p j) (p (j + 1)) (Finset.mem_insert_self _ _) hk _ h1
    rw [Finset.erase_insert hnotin] at h3
    exact h3

/-- Along places not visited before, the records of the travel are as many as the places visited: one
more than the hops. -/
theorem along_places_not_visited_before_the_records_are_as_many_as_the_places_visited (g : Nat)
    (p : Nat → Fin (g + 1)) (n : Nat)
    (hinj : ∀ m m', m ≤ n + 1 → m' ≤ n + 1 → p m = p m' → m = m') :
    (recordsOfTravel g p (n + 1)).card = n + 2 := by
  have e : recordsOfTravel g p (n + 1) = (Finset.range (n + 2)).image p := by
    ext k
    rw [a_place_is_a_record_of_a_travel_exactly_when_it_is_visited, Finset.mem_image]
    constructor
    · rintro ⟨m, hm, e⟩
      exact ⟨m, Finset.mem_range.mpr (by omega), e⟩
    · rintro ⟨m, hm, e⟩
      exact ⟨m, by have := Finset.mem_range.mp hm; omega, e⟩
  rw [e, Finset.card_image_of_injOn, Finset.card_range]
  intro m hm m' hm' hmm
  have h1 := Finset.mem_range.mp (Finset.mem_coe.mp hm)
  have h2 := Finset.mem_range.mp (Finset.mem_coe.mp hm')
  exact hinj m m' (by omega) (by omega) hmm

/-- Each hop after the first, to a place not visited before, takes a new record. -/
theorem each_hop_after_the_first_to_a_place_not_visited_before_takes_a_new_record (g : Nat)
    (p : Nat → Fin (g + 1)) (n : Nat)
    (hinj : ∀ m m', m ≤ n + 1 → m' ≤ n + 1 → p m = p m' → m = m') :
    ∀ i, i < n → recordsOfTravel g p (i + 1) ⊂ recordsOfTravel g p (i + 1 + 1) := by
  intro i hi
  have hsub : recordsOfTravel g p (i + 1) ⊆ recordsOfTravel g p (i + 1 + 1) :=
    Finset.subset_union_left
  refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨p (i + 1 + 1), ?_, ?_⟩
  · exact (a_place_is_a_record_of_a_travel_exactly_when_it_is_visited g p (i + 1) _).mpr
      ⟨i + 1 + 1, Nat.le_refl _, rfl⟩
  · intro hm
    obtain ⟨m, hm1, e⟩ := (a_place_is_a_record_of_a_travel_exactly_when_it_is_visited g p i _).mp hm
    have := hinj m (i + 1 + 1) (by omega) (by omega) e
    omega

/-- So the hops after the first to places not visited before are no more than the places of the
context less two. Pass 194's count of turns that each take a new record, under the cap of the places. -/
theorem hops_to_places_not_visited_before_are_capped_by_the_places_of_the_context (g : Nat)
    (p : Nat → Fin (g + 1)) (n : Nat)
    (hinj : ∀ m m', m ≤ n + 1 → m' ≤ n + 1 → p m = p m' → m = m') : n ≤ g + 1 - 2 := by
  have hcap : (recordsOfTravel g p (n + 1)).card ≤ g + 1 := by
    have h := Finset.card_le_univ (recordsOfTravel g p (n + 1))
    rw [Fintype.card_fin] at h
    exact h
  have h0 : (recordsOfTravel g p (0 + 1)).card = 2 :=
    along_places_not_visited_before_the_records_are_as_many_as_the_places_visited g p 0
      (fun m m' hm hm' => hinj m m' (by omega) (by omega))
  have h := APFPaper1.Records.under_a_cap_such_turns_are_no_more_than_the_records_still_to_be_had
    (fun i => recordsOfTravel g p (i + 1)) n (g + 1)
    (each_hop_after_the_first_to_a_place_not_visited_before_takes_a_new_record g p n hinj) hcap
  rw [h0] at h
  exact h

/-! ## Part 5. The world of 2026-11-20: a mark there is two places here -/

/-- The places of the two sides of a mark are two. -/
theorem the_two_sides_of_a_mark_have_two_places : Function.Injective sidePlace := by
  intro s t
  cases s <;> cases t <;> decide

/-- A reading protocol of the world of 2026-11-20 keeps as many records as the protocol of the places
of its sides keeps in a context of two places. A count only. -/
theorem a_reading_protocol_of_the_world_of_2026_11_20_keeps_as_many_records_as_the_protocol_of_the_places_of_its_sides
    (h : Fin 3) (l : List Bool) :
    (APFPaper6.MarkWorld.keptP h (APFPaper6.MarkWorld.pOf h l)).card =
      (kept 1 (pOf 1 (rowOf 1 (l.toFinset.image sidePlace)))).card := by
  rw [APFPaper6.MarkWorld.what_a_reading_protocol_keeps,
    the_protocol_of_a_set_of_places_keeps_those_places,
    Finset.card_image_of_injective _ the_two_sides_of_a_mark_have_two_places,
    Finset.card_image_of_injective]
  intro s t e
  exact (Prod.mk.inj e).2

end APFMark.Places

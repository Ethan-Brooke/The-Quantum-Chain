/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_in_the_world_of_several_places_to_hold_a_side_against_the_crossing_is_to_keep_its_record_the_wave_runs_without_end_at_one_bill_and_a_hop_moves_a_mark_from_one_place_to_another
title: In the world of several places, with the crossing at a place as the perturbation: to hold a distinction against the crossings a protocol must keep its record, so the hinge of passes 188 and 190 is a theorem there; the wave runs without end while the protocol keeps the same records and the marks drawn grow; the answer is not a change that commutes with the crossing; and a hop moves a mark from one place to another
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 06:39 Pacific time ("Yes"), given to this seat's question "Shall I
 bring the crossing and the wave into this world next?" A direction. No ruling.
 CONSULTED FIRST. Def_APFPaper1_Enforce_MaintainsAgainst, Def_APFPaper1_Enforce_HoldingIsDrawing and
 Def_APFPaper1_Enforce_HoldingOnAllThatIsHeldIsDrawing (this seat's, passes 184, 188 and 190): the hinge
 as typed there, a hypothesis of those passes. Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee
 (pass 189) and Def_APFPaper5_K1_PutBackAsFarAsRunsOfPerturbationsCanTell (this pass).
 Thm_APFPaper5_K1_the_wave_without_end_needs_only_... (this pass) for the wave on named hypotheses.
 Thm_APFMark_the_world_of_several_places_meets_the_declared_forms_... (pass 197) for the lemmas on the
 protocols. Thm_APFMark_a_step_with_no_mark_... (pass 191) for: a marked arrangement has a mark.
 Def_APFMark_TheCrossingInTheWorldOfSeveralPlaces for the data.
status: every theorem is said of SUPPLIED data: the world of pass 197 with the crossings supplied as the
 perturbations and a protocol's answer supplied as its being set beside what a crossing leaves. In that
 world the hinge is PROVED and is no hypothesis. Nothing here follows from the declared forms, and
 nothing here says the hinge follows from them.
statement: PART 1. The crossing at a place turns its side over and leaves every other place; what an
 answer leaves at a place. PART 2. To hold a distinction at a state against the crossings a protocol
 must keep its record; the hinge at each state and on all that is held; a protocol that keeps the
 record of a carried place holds its side; no protocol holds the unmarked side of an uncarried place.
 PART 3. The row marked at the carried places is held; two held states are one physical state; struck at
 a carried place a held state becomes that of the other places; the answer of a protocol that keeps
 exactly the carried places puts the held state back. PART 4. The protocol that keeps nothing changes no
 side; against perturbations that only set marks beside, the hinge fails; a run of crossings keeps two states that agree in value agreeing; the answer puts the held state
 back as far as runs of crossings can tell; it is not a change that commutes with the crossing; the wave
 runs without end. PART 5. Each answer at a kept place draws two more marks at least; the wave in
 marks. PART 6. The hop: it moves the mark from one place to another; the hop back puts the held state
 back; the number of marked places is as it was; what it leaves when given nothing; it is not a
 protocol.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_TheCrossingInTheWorldOfSeveralPlaces
import Definitions.Def_APFPaper1_Enforce_HoldingOnAllThatIsHeldIsDrawing
import Theorems.Thm_APFPaper5_K1_the_wave_without_end_needs_only_that_no_run_of_perturbations_tells_the_returned_state_from_the_held_one
import Theorems.Thm_APFMark_the_world_of_several_places_meets_the_declared_forms_costs_add_and_A2_keeps_exactly_what_the_occupant_carries

set_option autoImplicit false
namespace APFMark.Places

open LawsOfForm APFPaper1.Enforce
open APFMark.OnePlace (setBeside)

/-! ## Part 1. The crossing and the answer -/

theorem the_crossing_at_a_place_turns_its_side_over (g : Nat) (i : Fin (g + 1)) (x : Row g) :
    value (crossAt g i x i) = !(value (x i)) := by
  have e : crossAt g i x i = Form.cross (x i) := if_pos rfl
  rw [e]
  rfl

theorem the_crossing_at_a_place_leaves_every_other_place (g : Nat) (i : Fin (g + 1)) (x : Row g)
    (j : Fin (g + 1)) (h : j ≠ i) : crossAt g i x j = x j := if_neg h

/-- What an answer leaves at a place is marked exactly when the protocol keeps that place's record or
what the perturbation left there is marked. -/
theorem what_an_answer_leaves_at_a_place (g : Nat) (p : Pr g) (t : Row g → Row g) (x : Row g)
    (k : Fin (g + 1)) :
    value (answered g p t x k) = true ↔ k ∈ kept g p ∨ value (t x k) = true := by
  by_cases hk : k ∈ kept g p
  · have h := where_a_protocol_keeps_a_record_it_leaves_marked_whatever_it_is_given g p k hk
      (t x k)
    exact ⟨fun _ => Or.inl hk, fun _ => h⟩
  · have h := where_a_protocol_keeps_no_record_it_changes_no_value g p k hk (t x k)
    show value (fill (p.val k) (t x k)) = true ↔ _
    rw [h]
    exact ⟨fun hv => Or.inr hv, fun hv => hv.resolve_left hk⟩

/-! ## Part 2. The hinge -/

/-- To hold a distinction at a state against the crossings at a set of places that has its place, a
protocol must keep its record. -/
theorem to_hold_a_distinction_at_a_state_against_the_crossings_a_protocol_must_keep_its_record
    (g : Nat) (T : Finset (Fin (g + 1))) (p : Pr g) (d : Dist g) (hT : placeOf g d ∈ T)
    (x : Row g) (h : HoldsAt (crossingsAt g T) (reads g) (answered g) p d x) :
    placeOf g d ∈ kept g p := by
  by_contra hk
  have ht := h (crossAt g (placeOf g d)) ⟨placeOf g d, hT, rfl⟩
  have e := a_distinction_reads_the_value_at_its_place g d
  have e1 : reads g d (answered g p (crossAt g (placeOf g d)) x) =
      value (answered g p (crossAt g (placeOf g d)) x (placeOf g d)) := congrFun e _
  have e2 : reads g d x = value (x (placeOf g d)) := congrFun e x
  have e3 : value (answered g p (crossAt g (placeOf g d)) x (placeOf g d)) =
      value (crossAt g (placeOf g d) x (placeOf g d)) :=
    where_a_protocol_keeps_no_record_it_changes_no_value g p (placeOf g d) hk _
  rw [e1, e2, e3, the_crossing_at_a_place_turns_its_side_over] at ht
  cases hv : value (x (placeOf g d)) <;> rw [hv] at ht <;> exact absurd ht (by decide)

/-- The hinge of pass 188, at each state, is a theorem of this world: with every crossing as a
perturbation, to hold a distinction at a state is to draw it. -/
theorem in_the_world_of_several_places_the_hinge_holds_at_each_state (g : Nat)
    (H : Finset (Fin (g + 1))) :
    HoldingIsDrawing (crossingsAt g Finset.univ) (heldAt g H) (reads g) (answered g) (maint g)
      (suff g) (uses g) :=
  fun p d x _ h => ⟨maint g p, fun _ hr => hr, Finset.mem_coe.mpr
    (to_hold_a_distinction_at_a_state_against_the_crossings_a_protocol_must_keep_its_record g
      Finset.univ p d (Finset.mem_univ _) x h), trivial⟩

theorem the_row_marked_at_the_carried_places_is_held (g : Nat) (H : Finset (Fin (g + 1))) :
    heldAt g H (rowOf g H) := by
  intro i
  show value (if i ∈ H then marked else Form.blank) = true ↔ i ∈ H
  by_cases h : i ∈ H
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    exact ⟨fun hh => absurd hh (by decide), fun hh => absurd hh h⟩

/-- The hinge of pass 190, on all that is held, is a theorem of this world. -/
theorem in_the_world_of_several_places_the_hinge_holds_on_all_that_is_held (g : Nat)
    (H : Finset (Fin (g + 1))) :
    HoldingOnAllThatIsHeldIsDrawing (crossingsAt g Finset.univ) (heldAt g H) (reads g)
      (answered g) (maint g) (suff g) (uses g) :=
  fun p d hm => in_the_world_of_several_places_the_hinge_holds_at_each_state g H p d (rowOf g H)
    (the_row_marked_at_the_carried_places_is_held g H)
    (fun t ht => hm t ht (rowOf g H) (the_row_marked_at_the_carried_places_is_held g H))

/-- A protocol that keeps the record of a carried place holds its side on all that is held, against
every crossing. -/
theorem a_protocol_that_keeps_the_record_of_a_carried_place_holds_its_side (g : Nat)
    (H : Finset (Fin (g + 1))) (p : Pr g) (i : Fin (g + 1)) (hi : i ∈ H) (hk : i ∈ kept g p) :
    MaintainsAgainst (crossingsAt g Finset.univ) (heldAt g H) (reads g (dd g i))
      (answered g p) := by
  intro t _ x hx
  show value (answered g p t x i) = value (x i)
  rw [(what_an_answer_leaves_at_a_place g p t x i).mpr (Or.inl hk), (hx i).mpr hi]

/-- No protocol holds the unmarked side of an uncarried place against the crossings: a crossing there
draws a mark, and it stays. -/
theorem no_protocol_holds_the_unmarked_side_of_an_uncarried_place (g : Nat)
    (H : Finset (Fin (g + 1))) (p : Pr g) (j : Fin (g + 1)) (hj : j ∉ H) :
    ¬ MaintainsAgainst (crossingsAt g Finset.univ) (heldAt g H) (reads g (dd g j))
      (answered g p) := by
  intro h
  have hx := the_row_marked_at_the_carried_places_is_held g H
  have h1 : value (answered g p (crossAt g j) (rowOf g H) j) = value (rowOf g H j) :=
    h (crossAt g j) ⟨j, Finset.mem_univ j, rfl⟩ (rowOf g H) hx
  have hfalse : value (rowOf g H j) = false := by
    cases hv : value (rowOf g H j)
    · rfl
    · exact absurd ((hx j).mp hv) hj
  have hstruck : value (crossAt g j (rowOf g H) j) = true := by
    rw [the_crossing_at_a_place_turns_its_side_over, hfalse]
    rfl
  have htrue : value (answered g p (crossAt g j) (rowOf g H) j) = true :=
    (what_an_answer_leaves_at_a_place g p _ _ j).mpr (Or.inr hstruck)
  rw [htrue, hfalse] at h1
  exact absurd h1 (by decide)

/-! ## Part 3. The held states -/

/-- Two held states of one interface are one physical state. -/
theorem two_held_states_are_one_physical_state (g : Nat) (H : Finset (Fin (g + 1)))
    (x y : Row g) (hx : heldAt g H x) (hy : heldAt g H y) : follows g x = follows g y :=
  (two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_place g x y).mpr
    (fun i => Bool.eq_iff_iff.mpr ((hx i).trans (hy i).symm))

/-- Struck at a carried place, a held state becomes the held state of the other carried places. -/
theorem struck_at_a_carried_place_a_held_state_becomes_that_of_the_other_places (g : Nat)
    (H : Finset (Fin (g + 1))) (i : Fin (g + 1)) (hi : i ∈ H) (x : Row g) (hx : heldAt g H x) :
    heldAt g (H.erase i) (crossAt g i x) := by
  intro k
  by_cases hk : k = i
  · rw [hk, the_crossing_at_a_place_turns_its_side_over, (hx i).mpr hi]
    exact ⟨fun h => absurd h (by decide), fun h => absurd rfl (Finset.ne_of_mem_erase h)⟩
  · rw [the_crossing_at_a_place_leaves_every_other_place g i x k hk]
    exact ⟨fun h => Finset.mem_erase.mpr ⟨hk, (hx k).mp h⟩,
      fun h => (hx k).mpr (Finset.mem_erase.mp h).2⟩

/-- The answer of a protocol that keeps exactly the carried places puts the held state back: what it
leaves is held. -/
theorem the_answer_of_a_protocol_that_keeps_exactly_the_carried_places_puts_the_held_state_back
    (g : Nat) (H : Finset (Fin (g + 1))) (p : Pr g) (hk : kept g p = H) (i : Fin (g + 1))
    (hi : i ∈ H) (x : Row g) (hx : heldAt g H x) :
    heldAt g H (answered g p (crossAt g i) x) := by
  intro k
  rw [what_an_answer_leaves_at_a_place, hk]
  constructor
  · rintro (h | h)
    · exact h
    · exact Finset.mem_of_mem_erase
        ((struck_at_a_carried_place_a_held_state_becomes_that_of_the_other_places g H i hi x hx
          k).mp h)
  · intro h
    exact Or.inl h

/-! ## Part 4. The wave on named hypotheses, met here -/

/-- The protocol that keeps nothing changes no side. -/
theorem the_protocol_that_keeps_nothing_changes_no_side (g : Nat) (d : Dist g)
    (t : Row g → Row g) (x : Row g) :
    reads g d (answered g (pOf g (rowOf g ∅)) t x) = reads g d (t x) := by
  have e := a_distinction_reads_the_value_at_its_place g d
  have e1 : reads g d (answered g (pOf g (rowOf g ∅)) t x) =
      value (answered g (pOf g (rowOf g ∅)) t x (placeOf g d)) := congrFun e _
  have e2 : reads g d (t x) = value (t x (placeOf g d)) := congrFun e _
  rw [e1, e2]
  exact where_a_protocol_keeps_no_record_it_changes_no_value g _ _
    (by rw [the_protocol_of_a_set_of_places_keeps_those_places]; exact Finset.notMem_empty _) _

/-- What makes the hinge true here is that a crossing can turn a held side over. Against perturbations
that only set marks beside, the protocol that keeps nothing holds every carried side and draws nothing:
for that class the hinge fails wherever something is carried. -/
theorem against_perturbations_that_only_set_marks_beside_the_hinge_fails (g : Nat)
    (H : Finset (Fin (g + 1))) (i : Fin (g + 1)) (hi : i ∈ H) :
    ¬ HoldingOnAllThatIsHeldIsDrawing (markingsAt g Finset.univ) (heldAt g H) (reads g)
      (answered g) (maint g) (suff g) (uses g) := by
  intro hh
  have hm : MaintainsAgainst (markingsAt g Finset.univ) (heldAt g H) (reads g (dd g i))
      (answered g (pOf g (rowOf g ∅))) := by
    rintro t ⟨k, _, rfl⟩ x hx
    rw [the_protocol_that_keeps_nothing_changes_no_side]
    show value (markAt g k x i) = value (x i)
    rw [(hx i).mpr hi]
    by_cases hik : i = k
    · have e : markAt g k x i = Form.beside marked (x i) := if_pos hik
      rw [e]
      rfl
    · have e : markAt g k x i = x i := if_neg hik
      rw [e]
      exact (hx i).mpr hi
  obtain ⟨sigma, hs, hsuff, _⟩ := hh (pOf g (rowOf g ∅)) (dd g i) hm
  have h1 : placeOf g (dd g i) ∈ (↑(kept g (pOf g (rowOf g ∅))) : Set (Fin (g + 1))) :=
    hs hsuff
  rw [the_protocol_of_a_set_of_places_keeps_those_places] at h1
  exact absurd (Finset.mem_coe.mp h1) (Finset.notMem_empty _)

/-- A run of crossings keeps two states that agree in value at every place agreeing. -/
theorem a_run_of_crossings_keeps_two_states_that_agree_in_value_agreeing (g : Nat)
    (x y : Row g) (h : ∀ k, value (x k) = value (y k)) (ts : List (Row g → Row g))
    (hts : ∀ t ∈ ts, ∃ i, t = crossAt g i) :
    ∀ k, value (List.foldr (fun t z => t z) x ts k) = value (List.foldr (fun t z => t z) y ts k) := by
  induction ts with
  | nil => exact h
  | cons t ts ih =>
    obtain ⟨i, rfl⟩ := hts t (List.mem_cons.mpr (Or.inl rfl))
    have ih' := ih (fun s hs => hts s (List.mem_cons.mpr (Or.inr hs)))
    intro k
    show value (crossAt g i (List.foldr (fun t z => t z) x ts) k) =
      value (crossAt g i (List.foldr (fun t z => t z) y ts) k)
    by_cases hk : k = i
    · rw [hk, the_crossing_at_a_place_turns_its_side_over,
        the_crossing_at_a_place_turns_its_side_over, ih' i]
    · rw [the_crossing_at_a_place_leaves_every_other_place g i _ k hk,
        the_crossing_at_a_place_leaves_every_other_place g i _ k hk]
      exact ih' k

/-- The answer of a protocol that keeps exactly the carried places puts the held state back as far as
runs of crossings at the carried places can tell. -/
theorem the_answer_puts_the_held_state_back_as_far_as_runs_of_crossings_can_tell (g : Nat)
    (H : Finset (Fin (g + 1))) (p : Pr g) (hk : kept g p = H) (d : Dist g) :
    PutsBackAsFarAsRunsCanTell (crossingsAt g H) (heldAt g H) (reads g d) (answered g) p := by
  rintro t ⟨i, hi, rfl⟩ x hx
  have hback :=
    the_answer_of_a_protocol_that_keeps_exactly_the_carried_places_puts_the_held_state_back g H p
      hk i hi x hx
  refine ⟨hback, fun ts hts => ?_⟩
  have hagree : ∀ k, value (answered g p (crossAt g i) x k) = value (x k) :=
    fun k => Bool.eq_iff_iff.mpr ((hback k).trans (hx k).symm)
  have hrun := a_run_of_crossings_keeps_two_states_that_agree_in_value_agreeing g _ _ hagree ts
    (fun t ht => by
      obtain ⟨j, _, e⟩ := hts t ht
      exact ⟨j, e⟩)
  have e := a_distinction_reads_the_value_at_its_place g d
  have e1 : reads g d (List.foldr (fun t z => t z) (answered g p (crossAt g i) x) ts) =
      value (List.foldr (fun t z => t z) (answered g p (crossAt g i) x) ts (placeOf g d)) :=
    congrFun e _
  have e2 : reads g d (List.foldr (fun t z => t z) x ts) =
      value (List.foldr (fun t z => t z) x ts (placeOf g d)) := congrFun e _
  rw [e1, e2]
  exact hrun _

/-- The answer of a protocol is not a change that commutes with the crossing: the form of pass 189
fails here for every protocol, at every interface where something is carried. -/
theorem the_answer_of_a_protocol_is_not_a_change_that_commutes_with_the_crossing (g : Nat)
    (H : Finset (Fin (g + 1))) (p : Pr g) (i : Fin (g + 1)) (hi : i ∈ H) (d : Row g → Bool) :
    ¬ PutsBackUpToUnseen (crossingsAt g H) (heldAt g H) d (answered g) p := by
  intro hC
  obtain ⟨g', hg', eg'⟩ := hC (crossAt g i) ⟨i, hi, rfl⟩ (rowOf g H)
    (the_row_marked_at_the_carried_places_is_held g H)
  have hy : crossAt g i (fun k => if k = i then Form.blank else rowOf g H k) = rowOf g H := by
    funext k
    by_cases hk : k = i
    · rw [hk]
      show (if i = i then Form.cross (if i = i then Form.blank else rowOf g H i)
        else (if i = i then Form.blank else rowOf g H i)) = (if i ∈ H then marked else Form.blank)
      rw [if_pos rfl, if_pos rfl, if_pos hi]
      rfl
    · show (if k = i then Form.cross (if k = i then Form.blank else rowOf g H k)
        else (if k = i then Form.blank else rowOf g H k)) = rowOf g H k
      rw [if_neg hk, if_neg hk]
  have hcomm := hg'.2.2 (crossAt g i) ⟨i, hi, rfl⟩
    (fun k => if k = i then Form.blank else rowOf g H k)
  rw [hy, ← eg'] at hcomm
  have h1 := congrFun hcomm i
  obtain ⟨a, ha⟩ := (p.property : ∀ i, ∃ a : Form, p.val i = setBeside a) i
  have l : crossAt g i (g' (fun k => if k = i then Form.blank else rowOf g H k)) i =
      Form.cross (g' (fun k => if k = i then Form.blank else rowOf g H k) i) := if_pos rfl
  have r : answered g p (crossAt g i) (rowOf g H) i =
      Form.beside a (crossAt g i (rowOf g H) i) := by
    show fill (p.val i) (crossAt g i (rowOf g H) i) = _
    rw [ha]
    rfl
  rw [l, r] at h1
  exact Form.noConfusion h1

/-- The wave runs without end in the world of several places: a protocol that keeps exactly the carried
places, struck again and again by a crossing at a carried place, brings the side back each time. The
hypotheses of the wave theorem are met here and none is assumed. -/
theorem in_the_world_of_several_places_the_wave_runs_without_end (g : Nat)
    (H : Finset (Fin (g + 1))) (p : Pr g) (hk : kept g p = H) (i : Fin (g + 1)) (hi : i ∈ H) :
    ∃ t ∈ crossingsAt g H, ∃ x, heldAt g H x ∧ ∃ e : Nat → Row g, e 0 = x ∧
      ∀ j, heldAt g H (e j) ∧ e (j + 1) = answered g p t (e j) ∧
        ToldApartByNoRun (crossingsAt g H) (reads g (dd g i)) (e j) x ∧
        reads g (dd g i) (e j) = oscillator (reads g (dd g i) x) (2 * j) ∧
        reads g (dd g i) (t (e j)) = oscillator (reads g (dd g i) x) (2 * j + 1) :=
  APFPaper5.K1.put_back_as_far_as_runs_can_tell_gives_the_wave_without_end (crossingsAt g H)
    (heldAt g H) (reads g (dd g i)) (answered g) (fun q => i ∈ kept g q)
    (fun q hm => by
      have h := to_hold_a_distinction_at_a_state_against_the_crossings_a_protocol_must_keep_its_record
        g H q (dd g i) (by rw [the_distinction_of_a_place_has_that_place]; exact hi) (rowOf g H)
        (fun t ht => hm t ht (rowOf g H) (the_row_marked_at_the_carried_places_is_held g H))
      rwa [the_distinction_of_a_place_has_that_place] at h)
    (pOf g (rowOf g ∅))
    (by rw [the_protocol_of_a_set_of_places_keeps_those_places]; exact Finset.notMem_empty i)
    (fun t x => the_protocol_that_keeps_nothing_changes_no_side g (dd g i) t x)
    p (the_answer_puts_the_held_state_back_as_far_as_runs_of_crossings_can_tell g H p hk (dd g i))

/-! ## Part 5. The wave in marks -/

/-- Each answer at a kept place draws two more marks at least: the crossing, and what the protocol
sets beside it. -/
theorem each_answer_at_a_kept_place_draws_two_more_marks_at_least (g : Nat) (p : Pr g)
    (i : Fin (g + 1)) (hk : i ∈ kept g p) (y : Row g) :
    marksDrawn (y i) + 2 ≤ marksDrawn (answered g p (crossAt g i) y i) := by
  obtain ⟨a, rfl⟩ := every_protocol_is_the_protocol_of_a_row g p
  rw [what_the_protocol_of_a_row_keeps] at hk
  have ha : value (a i) = true := (Finset.mem_filter.mp hk).2
  have h1 := a_marked_arrangement_has_a_mark (a i) ha
  have e0 : crossAt g i y i = Form.cross (y i) := if_pos rfl
  have e : answered g (pOf g a) (crossAt g i) y i = Form.beside (a i) (Form.cross (y i)) := by
    show fill (setBeside (a i)) (crossAt g i y i) = _
    rw [e0]
    rfl
  rw [e]
  show marksDrawn (y i) + 2 ≤ marksDrawn (a i) + (marksDrawn (y i) + 1)
  omega

/-- The wave at a carried place, in marks: at every return the state is held and the place is marked;
after every strike it is the held state of the other places and the place is unmarked; and the marks
drawn at the place grow by two at least with each return, while the protocol, and so what it keeps and
its bill, are the same throughout. -/
theorem the_wave_at_a_carried_place_in_marks (g : Nat) (H : Finset (Fin (g + 1))) (p : Pr g)
    (hk : kept g p = H) (i : Fin (g + 1)) (hi : i ∈ H) (x : Row g) (hx : heldAt g H x)
    (j : Nat) :
    heldAt g H (waveRun g p i x j) ∧ heldAt g (H.erase i) (crossAt g i (waveRun g p i x j)) ∧
      value (waveRun g p i x j i) = true ∧ value (crossAt g i (waveRun g p i x j) i) = false ∧
      marksDrawn (x i) + 2 * j ≤ marksDrawn (waveRun g p i x j i) := by
  have key : heldAt g H (waveRun g p i x j) ∧
      marksDrawn (x i) + 2 * j ≤ marksDrawn (waveRun g p i x j i) := by
    induction j with
    | zero => exact ⟨hx, Nat.le_refl _⟩
    | succ j ih =>
      obtain ⟨hj, hm⟩ := ih
      refine ⟨the_answer_of_a_protocol_that_keeps_exactly_the_carried_places_puts_the_held_state_back
        g H p hk i hi _ hj, ?_⟩
      have h2 := each_answer_at_a_kept_place_draws_two_more_marks_at_least g p i
        (by rw [hk]; exact hi) (waveRun g p i x j)
      show marksDrawn (x i) + 2 * (j + 1) ≤
        marksDrawn (answered g p (crossAt g i) (waveRun g p i x j) i)
      omega
  obtain ⟨hj, hm⟩ := key
  have hv : value (waveRun g p i x j i) = true := (hj i).mpr hi
  refine ⟨hj, struck_at_a_carried_place_a_held_state_becomes_that_of_the_other_places g H i hi _
    hj, hv, ?_, hm⟩
  rw [the_crossing_at_a_place_turns_its_side_over, hv]
  rfl

/-! ## Part 6. The hop -/

/-- A hop moves the mark from one place to another: it takes the held state of a set of places, one of
them the first place and none of them the second, to the held state of the set with the second place
in the first one's stead. -/
theorem a_hop_moves_the_mark_from_one_place_to_another (g : Nat) (H : Finset (Fin (g + 1)))
    (i k : Fin (g + 1)) (hi : i ∈ H) (hk : k ∉ H) (x : Row g) (hx : heldAt g H x) :
    heldAt g (insert k (H.erase i)) (runProc g (hop g i k) x) := by
  have hki : k ≠ i := fun e => hk (e ▸ hi)
  intro j
  by_cases hji : j = i
  · have e : runProc g (hop g i k) x j = Form.cross (x j) := by
      show fill (if j = i then Hole.under Hole.here
        else if j = k then setBeside marked else Hole.here) (x j) = _
      rw [if_pos hji]
      rfl
    rw [e, hji]
    show (!(value (x i))) = true ↔ _
    rw [(hx i).mpr hi]
    constructor
    · intro h
      exact absurd h (by decide)
    · intro h
      rcases Finset.mem_insert.mp h with h1 | h1
      · exact absurd h1.symm hki
      · exact absurd rfl (Finset.ne_of_mem_erase h1)
  · by_cases hjk : j = k
    · have e : runProc g (hop g i k) x j = Form.beside marked (x j) := by
        show fill (if j = i then Hole.under Hole.here
          else if j = k then setBeside marked else Hole.here) (x j) = _
        rw [if_neg hji, if_pos hjk]
        rfl
      rw [e]
      exact ⟨fun _ => Finset.mem_insert.mpr (Or.inl hjk), fun _ => rfl⟩
    · have e : runProc g (hop g i k) x j = x j := by
        show fill (if j = i then Hole.under Hole.here
          else if j = k then setBeside marked else Hole.here) (x j) = _
        rw [if_neg hji, if_neg hjk]
        rfl
      rw [e]
      constructor
      · intro h
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hji, (hx j).mp h⟩))
      · intro h
        rcases Finset.mem_insert.mp h with h1 | h1
        · exact absurd h1 hjk
        · exact (hx j).mpr (Finset.mem_erase.mp h1).2

/-- The hop back puts the held state back: there and back, the state is again a held state of the
first set of places, and so the same physical state. -/
theorem the_hop_back_puts_the_held_state_back (g : Nat) (H : Finset (Fin (g + 1)))
    (i k : Fin (g + 1)) (hi : i ∈ H) (hk : k ∉ H) (x : Row g) (hx : heldAt g H x) :
    heldAt g H (runProc g (hop g k i) (runProc g (hop g i k) x)) ∧
      follows g (runProc g (hop g k i) (runProc g (hop g i k) x)) = follows g x := by
  have hki : k ≠ i := fun e => hk (e ▸ hi)
  have hk' : k ∉ H.erase i := fun h => hk (Finset.mem_of_mem_erase h)
  have h1 := a_hop_moves_the_mark_from_one_place_to_another g H i k hi hk x hx
  have hi' : i ∉ insert k (H.erase i) := by
    intro h
    rcases Finset.mem_insert.mp h with h2 | h2
    · exact hki h2.symm
    · exact absurd rfl (Finset.ne_of_mem_erase h2)
  have h2 := a_hop_moves_the_mark_from_one_place_to_another g (insert k (H.erase i)) k i
    (Finset.mem_insert_self k _) hi' _ h1
  rw [Finset.erase_insert hk', Finset.insert_erase hi] at h2
  exact ⟨h2, two_held_states_are_one_physical_state g H _ _ h2 hx⟩

/-- A hop leaves the number of marked places as it was. -/
theorem a_hop_leaves_the_number_of_marked_places_as_it_was (g : Nat) (H : Finset (Fin (g + 1)))
    (i k : Fin (g + 1)) (hi : i ∈ H) (hk : k ∉ H) : (insert k (H.erase i)).card = H.card := by
  have hk' : k ∉ H.erase i := fun h => hk (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hk', Finset.card_erase_add_one hi]

/-- Given nothing, a hop leaves a mark at its two places and at no other. -/
theorem given_nothing_a_hop_leaves_a_mark_at_its_two_places_and_at_no_other (g : Nat)
    (i k j : Fin (g + 1)) : value (fill (hop g i k j) Form.blank) = true ↔ j = i ∨ j = k := by
  by_cases hji : j = i
  · have e : hop g i k j = Hole.under Hole.here := if_pos hji
    rw [e]
    exact ⟨fun _ => Or.inl hji, fun _ => rfl⟩
  · by_cases hjk : j = k
    · have e : hop g i k j = setBeside marked := by
        show (if j = i then Hole.under Hole.here
          else if j = k then setBeside marked else Hole.here) = _
        rw [if_neg hji, if_pos hjk]
      rw [e]
      exact ⟨fun _ => Or.inr hjk, fun _ => rfl⟩
    · have e : hop g i k j = Hole.here := by
        show (if j = i then Hole.under Hole.here
          else if j = k then setBeside marked else Hole.here) = _
        rw [if_neg hji, if_neg hjk]
      rw [e]
      constructor
      · intro h
        exact absurd h (by decide)
      · rintro (h | h)
        · exact absurd h hji
        · exact absurd h hjk

/-- A hop is a process and not a protocol. -/
theorem a_hop_is_not_a_protocol (g : Nat) (i k : Fin (g + 1)) : hop g i k ∉ protocols g := by
  intro h
  obtain ⟨a, ha⟩ := (h : ∀ j, ∃ a : Form, hop g i k j = setBeside a) i
  have e : hop g i k i = Hole.under Hole.here := if_pos rfl
  rw [e] at ha
  exact Hole.noConfusion ha

end APFMark.Places

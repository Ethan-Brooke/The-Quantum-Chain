/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-02; not gated, not reviewed)
name: APFSib_on_the_grid_after_a_making_no_word_that_keeps_no_record_brings_a_way_back_to_one_place_on_one_side_so_what_holds_it_there_against_a_making_on_the_next_mark_keeps_its_record
title: On the grid with one way: after a making, no word that keeps no record brings the way back to one place on
 one side. So what holds a way at a place on a side against a making on the next mark keeps that record, and
 the making of that side after three records of the rule does hold it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-02 12:56 Pacific: "lets figure this out -The grid half does not carry it."
 CONSULTED FIRST. The builder's grid with one way and his file on it of 2026-11-18 (a making leaves what is held
 at one place; after a making and one record of the rule the two sides of the next mark are at two places; a
 side can be gained only inside a box that widens with each record). That file has the case of one record and a
 bound from outside; the statement for every number of records is added here. This seat's file on the far
 corner of a word of ticks through links, whose argument theorem 5 follows on the plain grid. The builder's pass
 184 (MaintainsAgainst). This seat's row 285, whose shape theorem 19 follows.
status: PROVED, from the files named. The grid with one way is SUPPLIED. Its bill is its own: a making keeps its
 record and a record of the rule keeps none. That what is held is a way wholly at a place on a side, that the
 perturbations are the two makings on the next mark, and that an answer is a word from the mark back to the
 mark, are typing CHOICES of this seat and are not ruled. No form of an input is typed or proposed.
statement: in words.
 1, 2. A place ahead is one level up, and a place behind one level down.
 3, 4. A number wholly on one heading, laid along the next axis, has both parts.
 5, 6. (a_record_of_the_rule_moves_the_far_end_one_level_up_..., ..._the_near_end_one_level_down_...) A record of
    the rule moves the far end up and the near end down, and leaves the side with the axis open at the one and
    the side against it open at the other.
 7. (what_a_making_leaves_has_both_ends) What a making leaves has both ends.
 8. (after_a_record_of_the_rule_both_ends_stay_and_both_sides_are_open) After a record of the rule both ends
    stay and both sides of the present mark are open somewhere.
 9, 10. Where both sides are open the way is not wholly at a place on a side; and a way wholly at a place on a
    side is at no other.
 11. (a_word_from_a_field_with_both_ends_leaves_both_sides_open_or_ends_on_a_making_or_moves_nothing) THE LEMMA.
    A word from a field with both ends leaves both sides open, or keeps the record of a making of the present
    mark and leaves the way wholly there, or moves nothing.
 12. (from_what_a_making_leaves_a_word_that_keeps_no_record_moves_nothing_or_leaves_both_sides_open) From what a
    making leaves, a word that keeps no record moves nothing or leaves both sides open.
 13. (after_a_making_no_word_that_keeps_no_record_brings_the_way_back_to_one_place_on_one_side) NO RETURN FOR
    NOTHING. After a making, a word that keeps no record ends with the way wholly at a place on a side only if
    it moved nothing.
 14 to 18. The reading; a number wholly on a side has both parts once laid along the next axis; both strikes
    run from a way wholly at a place on a side; a strike that runs is a word that keeps only its making's
    record and leaves both sides open; some state is wholly at each place on each side.
 19. (on_the_grid_what_holds_a_way_at_a_place_on_a_side_against_a_making_on_the_next_mark_keeps_its_record) THE
    HINGE HERE. What maintains a way wholly at its place on its side, against the two makings on the next
    mark, answering by a word from the mark back to the mark, keeps that side's record at that place.
 20 to 24. A count of five records of the rule after a making one place off, for each axis and for all, and
    that three turns of the axis come back.
 25. (after_each_strike_three_records_of_the_rule_leave_both_sides_open_at_the_held_place) After each strike,
    three records of the rule leave both sides open at the held place.
 26 to 28. THE HINGE IS NOT EMPTY. The answer, three records of the rule and the making of the held side at its
    place, runs after each strike, leaves the way wholly there, keeps exactly that record, and so maintains.
note: This is the grid with ONE way. The grid's half of the one world has two ways and the mark of the pair, and
 nothing here is typed of it. The answer's word ends three turns on, which theorem 24 says is the same mark; it
 is not typed as a word from the mark to the mark, so theorem 19 is not called on it, and theorems 26 to 28 are
 said of it directly. Nothing here says the hinge follows from the six inputs. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_OnTheGridTheTwoEndsOfWhatIsHeldBothSidesOpenAWayWhollyAtAPlaceOnASideAStrikeOnTheNextMarkAndAnAnswer
import Definitions.Def_APFPaper1_Enforce_MaintainsAgainst
import Theorems.Thm_APFPaper6_marks_on_the_grid_a_way_between_places_meets_marks

set_option autoImplicit false

namespace APFSib.GridHingeThm

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6 APFSib.GridHinge

/-- The place ahead along any axis is one level up. -/
theorem the_place_ahead_is_one_level_up (k : Fin 3) (p : V3) : level (ahead k p) = level p + 1 := by
  rcases every_axis k with rfl | rfl | rfl
  · show p.x + 1 + p.y + p.z = p.x + p.y + p.z + 1
    omega
  · show p.x + (p.y + 1) + p.z = p.x + p.y + p.z + 1
    omega
  · show p.x + p.y + (p.z + 1) = p.x + p.y + p.z + 1
    omega

/-- The place behind along any axis is one level down. -/
theorem the_place_behind_is_one_level_down (k : Fin 3) (p : V3) : level (behind k p) = level p - 1 := by
  rcases every_axis k with rfl | rfl | rfl
  · show p.x - 1 + p.y + p.z = p.x + p.y + p.z - 1
    omega
  · show p.x + (p.y - 1) + p.z = p.x + p.y + p.z - 1
    omega
  · show p.x + p.y + (p.z - 1) = p.x + p.y + p.z - 1
    omega

/-- A number wholly on the heading with the axis, laid along the next axis, has a part with it and a part against
it. -/
theorem a_part_with_the_axis_laid_along_the_next_axis_has_both_parts (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    MarkWorld.SideOpen true (MarkWorld.relay ⟨a, b, 0, 0⟩) ∧
      MarkWorld.SideOpen false (MarkWorld.relay ⟨a, b, 0, 0⟩) := by
  rcases h with h | h
  · exact ⟨Or.inl (by show a - 0 ≠ 0; omega), Or.inl (by show a + 0 ≠ 0; omega)⟩
  · exact ⟨Or.inr (by show b + 0 ≠ 0; omega), Or.inr (by show b - 0 ≠ 0; omega)⟩

/-- So has a number wholly on the heading against the axis. -/
theorem a_part_against_the_axis_laid_along_the_next_axis_has_both_parts (c d : ℤ) (h : c ≠ 0 ∨ d ≠ 0) :
    MarkWorld.SideOpen true (MarkWorld.relay ⟨0, 0, c, d⟩) ∧
      MarkWorld.SideOpen false (MarkWorld.relay ⟨0, 0, c, d⟩) := by
  rcases h with h | h
  · exact ⟨Or.inr (by show (0 : ℤ) + c ≠ 0; omega), Or.inr (by show (0 : ℤ) - c ≠ 0; omega)⟩
  · exact ⟨Or.inl (by show (0 : ℤ) - d ≠ 0; omega), Or.inl (by show (0 : ℤ) + d ≠ 0; omega)⟩

/-- A record of the rule moves the far end one level up. At the new far end the side with the axis is open, and
only that side. -/
theorem a_record_of_the_rule_moves_the_far_end_one_level_up_and_the_side_with_the_axis_is_open_there (k : Fin 3) (ψ : V3 → Num4) (M : ℤ) (h : FarEnd ψ M) :
    FarEnd (tickField k ψ) (M + 1) ∧ ∃ p : V3, MarkWorld.SideOpen true (tickField k ψ p) := by
  obtain ⟨hz, p, hp, ho⟩ := h
  have e2 : ψ (ahead k (ahead k p)) = ⟨0, 0, 0, 0⟩ := hz _ (by
    rw [the_place_ahead_is_one_level_up, the_place_ahead_is_one_level_up, hp]; omega)
  have e1 : behind k (ahead k p) = p := the_place_behind_the_place_ahead k p
  have ev : tickField k ψ (ahead k p) =
      ⟨(MarkWorld.relay (ψ p)).r, (MarkWorld.relay (ψ p)).x, 0, 0⟩ := by
    show (⟨(MarkWorld.relay (ψ (behind k (ahead k p)))).r, (MarkWorld.relay (ψ (behind k (ahead k p)))).x,
      (MarkWorld.relay (ψ (ahead k (ahead k p)))).y, (MarkWorld.relay (ψ (ahead k (ahead k p)))).z⟩ : Num4) = _
    rw [e1, e2]
    ext <;> simp [MarkWorld.relay]
  have ho' : MarkWorld.SideOpen true (tickField k ψ (ahead k p)) := by
    rw [ev]
    exact ho
  refine ⟨⟨fun p' hp' => ?_, ahead k p, by rw [the_place_ahead_is_one_level_up, hp], ?_⟩, ahead k p, ho'⟩
  · have z1 : ψ (behind k p') = ⟨0, 0, 0, 0⟩ := hz _ (by rw [the_place_behind_is_one_level_down]; omega)
    have z2 : ψ (ahead k p') = ⟨0, 0, 0, 0⟩ := hz _ (by rw [the_place_ahead_is_one_level_up]; omega)
    show (⟨(MarkWorld.relay (ψ (behind k p'))).r, (MarkWorld.relay (ψ (behind k p'))).x,
      (MarkWorld.relay (ψ (ahead k p'))).y, (MarkWorld.relay (ψ (ahead k p'))).z⟩ : Num4) = _
    rw [z1, z2]
    ext <;> simp [MarkWorld.relay]
  · rw [ev]
    exact (a_part_with_the_axis_laid_along_the_next_axis_has_both_parts _ _ ho).1

/-- A record of the rule moves the near end one level down. At the new near end the side against the axis is
open. -/
theorem a_record_of_the_rule_moves_the_near_end_one_level_down_and_the_side_against_the_axis_is_open_there (k : Fin 3) (ψ : V3 → Num4) (m : ℤ) (h : NearEnd ψ m) :
    NearEnd (tickField k ψ) (m - 1) ∧ ∃ p : V3, MarkWorld.SideOpen false (tickField k ψ p) := by
  obtain ⟨hz, p, hp, ho⟩ := h
  have e2 : ψ (behind k (behind k p)) = ⟨0, 0, 0, 0⟩ := hz _ (by
    rw [the_place_behind_is_one_level_down, the_place_behind_is_one_level_down, hp]; omega)
  have e1 : ahead k (behind k p) = p := the_place_ahead_of_the_place_behind k p
  have ev : tickField k ψ (behind k p) =
      ⟨0, 0, (MarkWorld.relay (ψ p)).y, (MarkWorld.relay (ψ p)).z⟩ := by
    show (⟨(MarkWorld.relay (ψ (behind k (behind k p)))).r, (MarkWorld.relay (ψ (behind k (behind k p)))).x,
      (MarkWorld.relay (ψ (ahead k (behind k p)))).y, (MarkWorld.relay (ψ (ahead k (behind k p)))).z⟩ : Num4) = _
    rw [e1, e2]
    ext <;> simp [MarkWorld.relay]
  have ho' : MarkWorld.SideOpen false (tickField k ψ (behind k p)) := by
    rw [ev]
    exact ho
  refine ⟨⟨fun p' hp' => ?_, behind k p, by rw [the_place_behind_is_one_level_down, hp], ?_⟩, behind k p, ho'⟩
  · have z1 : ψ (behind k p') = ⟨0, 0, 0, 0⟩ := hz _ (by rw [the_place_behind_is_one_level_down]; omega)
    have z2 : ψ (ahead k p') = ⟨0, 0, 0, 0⟩ := hz _ (by rw [the_place_ahead_is_one_level_up]; omega)
    show (⟨(MarkWorld.relay (ψ (behind k p'))).r, (MarkWorld.relay (ψ (behind k p'))).x,
      (MarkWorld.relay (ψ (ahead k p'))).y, (MarkWorld.relay (ψ (ahead k p'))).z⟩ : Num4) = _
    rw [z1, z2]
    ext <;> simp [MarkWorld.relay]
  · rw [ev]
    exact (a_part_against_the_axis_laid_along_the_next_axis_has_both_parts _ _ ho).2


/-- What a making leaves has both ends, at the level of its place. -/
theorem what_a_making_leaves_has_both_ends (p : V3) (k : Fin 3) (s : Bool) (x : St)
    (ho : MarkWorld.SideOpen s (x.2 p)) : HasEnds (made p k s x).2 := by
  have e : (made p k s x).2 p = MarkWorld.partOn s (x.2 p) := if_pos rfl
  have hz : ∀ p' : V3, p' ≠ p → (made p k s x).2 p' = ⟨0, 0, 0, 0⟩ := fun p' h => if_neg h
  have hboth : MarkWorld.SideOpen true (MarkWorld.relay ((made p k s x).2 p)) ∧
      MarkWorld.SideOpen false (MarkWorld.relay ((made p k s x).2 p)) := by
    rw [e]
    cases s
    · exact a_part_against_the_axis_laid_along_the_next_axis_has_both_parts _ _ ho
    · exact a_part_with_the_axis_laid_along_the_next_axis_has_both_parts _ _ ho
  exact ⟨level p, level p,
    ⟨fun p' hp' => hz p' (fun h => by rw [h] at hp'; exact lt_irrefl _ hp'), p, rfl, hboth.1⟩,
    ⟨fun p' hp' => hz p' (fun h => by rw [h] at hp'; exact lt_irrefl _ hp'), p, rfl, hboth.2⟩⟩

/-- After a record of the rule a field with both ends still has both, and both sides of the present mark are open
somewhere. -/
theorem after_a_record_of_the_rule_both_ends_stay_and_both_sides_are_open (k : Fin 3) (ψ : V3 → Num4)
    (h : HasEnds ψ) : HasEnds (tickField k ψ) ∧ BothOpen (tickField k ψ) := by
  obtain ⟨M, m, hM, hm⟩ := h
  obtain ⟨f1, f2⟩ := a_record_of_the_rule_moves_the_far_end_one_level_up_and_the_side_with_the_axis_is_open_there k ψ M hM
  obtain ⟨n1, n2⟩ := a_record_of_the_rule_moves_the_near_end_one_level_down_and_the_side_against_the_axis_is_open_there k ψ m hm
  exact ⟨⟨M + 1, m - 1, f1, n1⟩, f2, n2⟩

/-- Where both sides of the present mark are open somewhere, the way is not wholly at any place on any side. -/
theorem where_both_sides_are_open_the_way_is_not_wholly_at_a_place_on_a_side (p : V3) (s : Bool)
    (ψ : V3 → Num4) (h : BothOpen ψ) : ¬ WhollyAt p s ψ := by
  rintro ⟨_, h2, h3⟩
  have key : ∃ p' : V3, MarkWorld.SideOpen (!s) (ψ p') := by
    cases s
    · exact h.1
    · exact h.2
  obtain ⟨p', hp'⟩ := key
  by_cases e : p' = p
  · rw [e] at hp'
    exact h2 hp'
  · exact h3 p' e _ hp'

/-- A way wholly at a place on a side is wholly at no other place and on no other side. -/
theorem a_way_wholly_at_a_place_on_a_side_is_at_no_other (p p' : V3) (s s' : Bool) (ψ : V3 → Num4)
    (h : WhollyAt p s ψ) (h' : WhollyAt p' s' ψ) : p' = p ∧ s' = s := by
  have e : p' = p := by
    by_contra hne
    exact h.2.2 p' hne s' h'.1
  subst e
  refine ⟨rfl, ?_⟩
  by_contra hne
  have e2 : s' = !s := by
    cases s <;> cases s' <;> first | rfl | exact absurd rfl hne
  rw [e2] at h'
  exact h.2.1 h'.1

/-- THE LEMMA. A word that runs from a field with both ends does one of three things. It leaves both sides of the
present mark open somewhere. Or it keeps the record of a making of the present mark, and leaves the way wholly
at that making's place on its side. Or it leaves the field and the mark as they were. -/
theorem a_word_from_a_field_with_both_ends_leaves_both_sides_open_or_ends_on_a_making_or_moves_nothing
    (c : Fin 3) {h k : Fin 3} (W : Word Fr h k) :
    ∀ x y : St, Executes step W x y → HasEnds x.2 →
      (HasEnds y.2 ∧ BothOpen y.2) ∨
        (∃ (p : V3) (s : Bool),
          (p, k, s) ∈ keptByFragments (Rec := fun _ => Rc) keptFrag c W ∧ WhollyAt p s y.2) ∨
          (y.2 = x.2 ∧ h = k) := by
  induction W with
  | nil g =>
      intro x y he _
      have e : x = y := he
      exact Or.inr (Or.inr ⟨by rw [e], rfl⟩)
  | cons f w ih =>
      intro x y he hx
      obtain ⟨z, ⟨hr, hz⟩, hw⟩ := he
      cases f with
      | rd p s =>
          subst hz
          rcases ih _ y hw hx with h1 | ⟨p', s', hm, hwh⟩ | ⟨e1, e2⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨p', s', Finset.mem_union_right _ hm, hwh⟩)
          · exact Or.inr (Or.inr ⟨e1, e2⟩)
      | mk p k' s =>
          subst hz
          rcases ih _ y hw (what_a_making_leaves_has_both_ends p _ s x hr) with
            h1 | ⟨p', s', hm, hwh⟩ | ⟨e1, e2⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨p', s', Finset.mem_union_right _ hm, hwh⟩)
          · subst e2
            refine Or.inr (Or.inl ⟨p, s, Finset.mem_union_left _ (Finset.mem_singleton_self _), ?_⟩)
            rw [e1]
            exact after_a_making_that_side_at_that_place_and_no_side_anywhere_else p _ s x hr
      | tick =>
          rename_i g0 k0
          subst hz
          have h3 := after_a_record_of_the_rule_both_ends_stay_and_both_sides_are_open (g0 + 1) x.2 hx
          rcases ih _ y hw h3.1 with h1 | ⟨p', s', hm, hwh⟩ | ⟨e1, _⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨p', s', Finset.mem_union_right _ hm, hwh⟩)
          · exact Or.inl ⟨by rw [e1]; exact h3.1, by rw [e1]; exact h3.2⟩

/-- From what a making leaves, a word that keeps no record leaves the field and the mark as they were, or leaves
both sides of the present mark open somewhere. -/
theorem from_what_a_making_leaves_a_word_that_keeps_no_record_moves_nothing_or_leaves_both_sides_open
    (c : Fin 3) (p : V3) (k0 : Fin 3) (s : Bool) (x : St) (ho : MarkWorld.SideOpen s (x.2 p))
    {k : Fin 3} (W : Word Fr k0 k) (y : St)
    (hk : keptByFragments (Rec := fun _ => Rc) keptFrag c W = ∅)
    (he : Executes step W (made p k0 s x) y) :
    BothOpen y.2 ∨ (y.2 = (made p k0 s x).2 ∧ k0 = k) := by
  rcases a_word_from_a_field_with_both_ends_leaves_both_sides_open_or_ends_on_a_making_or_moves_nothing
    c W _ y he (what_a_making_leaves_has_both_ends p k0 s x ho) with h1 | ⟨p', s', hm, _⟩ | h3
  · exact Or.inl h1.2
  · rw [hk] at hm
    exact absurd hm (Finset.notMem_empty _)
  · exact Or.inr h3

/-- NO RETURN FOR NOTHING. After a making, a word that keeps no record ends with the way wholly at a place on a
side only if it left the field and the mark as they were. -/
theorem after_a_making_no_word_that_keeps_no_record_brings_the_way_back_to_one_place_on_one_side
    (c : Fin 3) (p : V3) (k0 : Fin 3) (s : Bool) (x : St) (ho : MarkWorld.SideOpen s (x.2 p))
    {k : Fin 3} (W : Word Fr k0 k) (y : St)
    (hk : keptByFragments (Rec := fun _ => Rc) keptFrag c W = ∅)
    (he : Executes step W (made p k0 s x) y) (p' : V3) (s' : Bool) (hw : WhollyAt p' s' y.2) :
    y.2 = (made p k0 s x).2 ∧ k0 = k := by
  rcases from_what_a_making_leaves_a_word_that_keeps_no_record_moves_nothing_or_leaves_both_sides_open
    c p k0 s x ho W y hk he with h1 | h3
  · exact absurd hw (where_both_sides_are_open_the_way_is_not_wholly_at_a_place_on_a_side p' s' _ h1)
  · exact h3

/-- The reading is true exactly where the way is wholly at the place on the side. -/
theorem the_reading_is_true_exactly_where_the_way_is_wholly_at_the_place_on_the_side (p : V3) (s : Bool) (x : St) : isWhollyAt p s x = true ↔ WhollyAt p s x.2 :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- A number wholly on one side, laid along the next axis, has both parts. -/
theorem what_is_wholly_on_a_side_laid_along_the_next_axis_has_both_parts (s : Bool) (q : Num4)
    (h1 : MarkWorld.SideOpen s q) (h2 : ¬ MarkWorld.SideOpen (!s) q) :
    MarkWorld.SideOpen true (MarkWorld.relay q) ∧ MarkWorld.SideOpen false (MarkWorld.relay q) := by
  cases s
  · have h3 : q.r = 0 ∧ q.x = 0 := by
      constructor
      · by_contra h; exact h2 (Or.inl h)
      · by_contra h; exact h2 (Or.inr h)
    have h1' : q.y ≠ 0 ∨ q.z ≠ 0 := h1
    constructor
    · show q.r - q.z ≠ 0 ∨ q.x + q.y ≠ 0
      omega
    · show q.r + q.z ≠ 0 ∨ q.x - q.y ≠ 0
      omega
  · have h3 : q.y = 0 ∧ q.z = 0 := by
      constructor
      · by_contra h; exact h2 (Or.inl h)
      · by_contra h; exact h2 (Or.inr h)
    have h1' : q.r ≠ 0 ∨ q.x ≠ 0 := h1
    constructor
    · show q.r - q.z ≠ 0 ∨ q.x + q.y ≠ 0
      omega
    · show q.r + q.z ≠ 0 ∨ q.x - q.y ≠ 0
      omega

/-- From a way wholly at a place on a side, after a record of the rule the side with the axis is open one place
ahead and the side against it one place behind. So both strikes run. -/
theorem from_a_way_wholly_at_a_place_on_a_side_after_a_record_of_the_rule_it_can_be_made_ahead_and_behind
    (g : Fin 3) (p : V3) (s : Bool) (x : St) (hx : WhollyAt p s x.2) :
    MarkWorld.SideOpen true ((act (Fr.tick g) x).2 (ahead (g + 1) p)) ∧
      MarkWorld.SideOpen false ((act (Fr.tick g) x).2 (behind (g + 1) p)) := by
  obtain ⟨a, b⟩ := what_is_wholly_on_a_side_laid_along_the_next_axis_has_both_parts s (x.2 p) hx.1 hx.2.1
  constructor
  · show (MarkWorld.relay (x.2 (behind (g + 1) (ahead (g + 1) p)))).r ≠ 0 ∨
      (MarkWorld.relay (x.2 (behind (g + 1) (ahead (g + 1) p)))).x ≠ 0
    rw [the_place_behind_the_place_ahead]
    exact a
  · show (MarkWorld.relay (x.2 (ahead (g + 1) (behind (g + 1) p)))).y ≠ 0 ∨
      (MarkWorld.relay (x.2 (ahead (g + 1) (behind (g + 1) p)))).z ≠ 0
    rw [the_place_ahead_of_the_place_behind]
    exact b

/-- A strike that runs is a word of the world. It keeps the record of its making and no other, and it leaves a
field with both ends and both sides of the present mark open. -/
theorem a_strike_that_runs_is_a_word_that_keeps_only_its_makings_record_and_leaves_both_sides_open
    (g : Fin 3) (p' : V3) (t : Bool) (x : St)
    (ho : MarkWorld.SideOpen t ((act (Fr.tick g) x).2 p')) :
    Executes step (strikeWord g p' t) x (afterAStrike g p' t x) ∧
      keptByFragments (Rec := fun _ => Rc) keptFrag g (strikeWord g p' t) = {(p', g + 1, t)} ∧
        HasEnds (afterAStrike g p' t x).2 ∧ BothOpen (afterAStrike g p' t x).2 := by
  have h0 := what_a_making_leaves_has_both_ends p' (g + 1) t (act (Fr.tick g) x) ho
  have h1 := after_a_record_of_the_rule_both_ends_stay_and_both_sides_are_open (g + 1 + 1) _ h0
  have h2 := after_a_record_of_the_rule_both_ends_stay_and_both_sides_are_open (g + 1 + 1 + 1) _ h1.1
  refine ⟨⟨_, ⟨trivial, rfl⟩, _, ⟨ho, rfl⟩, _, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩, rfl⟩, ?_, h2.1, h2.2⟩
  show (∅ : Finset Rc) ∪ ({(p', g + 1, t)} ∪ (∅ ∪ (∅ ∪ ∅))) = {(p', g + 1, t)}
  simp

/-- Some state has the way wholly at each place on each side. -/
theorem some_state_is_wholly_at_each_place_on_each_side (p : V3) (s : Bool) :
    ∃ x : St, WhollyAt p s x.2 := by
  refine ⟨made p 0 s (fun _ => false, onlyAt p ⟨1, 0, 1, 0⟩),
    after_a_making_that_side_at_that_place_and_no_side_anywhere_else p 0 s _ ?_⟩
  show MarkWorld.SideOpen s (onlyAt p ⟨1, 0, 1, 0⟩ p)
  rw [show onlyAt p ⟨1, 0, 1, 0⟩ p = ⟨1, 0, 1, 0⟩ from if_pos rfl]
  cases s
  · exact Or.inl one_ne_zero
  · exact Or.inl one_ne_zero

/-- THE HINGE HERE. Let each protocol answer a strike by running a word from the mark back to the mark. A protocol
that maintains the way wholly at its place on its side, against the two makings on the next mark, keeps the
record of that side of that mark at that place. -/
theorem on_the_grid_what_holds_a_way_at_a_place_on_a_side_against_a_making_on_the_next_mark_keeps_its_record
    {P : Type*} (g : Fin 3) (p : V3) (s : Bool) (word : P → Word Fr g g)
    (after : P → (St → St) → St → St)
    (hrun : ∀ pr, ∀ t ∈ strikes g p, ∀ x : St, WhollyAt p s x.2 →
      Executes step (word pr) (t x) (after pr t x)) :
    ∀ pr, APFPaper1.Enforce.MaintainsAgainst (strikes g p) (fun x : St => WhollyAt p s x.2)
        (isWhollyAt p s) (after pr) →
      (p, g, s) ∈ keptByFragments (Rec := fun _ => Rc) keptFrag g (word pr) := by
  intro pr hp
  obtain ⟨x0, hx0⟩ := some_state_is_wholly_at_each_place_on_each_side p s
  have ht : afterAStrike g (ahead (g + 1) p) true ∈ strikes g p := Set.mem_insert _ _
  have hm := hp _ ht x0 hx0
  have hy : WhollyAt p s (after pr (afterAStrike g (ahead (g + 1) p) true) x0).2 :=
    (the_reading_is_true_exactly_where_the_way_is_wholly_at_the_place_on_the_side p s _).mp (hm.trans ((the_reading_is_true_exactly_where_the_way_is_wholly_at_the_place_on_the_side p s x0).mpr hx0))
  have hs := a_strike_that_runs_is_a_word_that_keeps_only_its_makings_record_and_leaves_both_sides_open
    g (ahead (g + 1) p) true x0
    (from_a_way_wholly_at_a_place_on_a_side_after_a_record_of_the_rule_it_can_be_made_ahead_and_behind
      g p s x0 hx0).1
  rcases a_word_from_a_field_with_both_ends_leaves_both_sides_open_or_ends_on_a_making_or_moves_nothing
    g (word pr) _ _ (hrun pr _ ht x0 hx0) hs.2.2.1 with h1 | ⟨p', s', hm', hw'⟩ | ⟨e1, _⟩
  · exact absurd hy (where_both_sides_are_open_the_way_is_not_wholly_at_a_place_on_a_side p s _ h1.2)
  · obtain ⟨rfl, rfl⟩ := a_way_wholly_at_a_place_on_a_side_is_at_no_other p p' s s' _ hy hw'
    exact hm'
  · rw [e1] at hy
    exact absurd hy
      (where_both_sides_are_open_the_way_is_not_wholly_at_a_place_on_a_side p s _ hs.2.2.2)

/-- A count, for the first axis. After a making one place ahead on the side with the second axis, or one place
behind on the side against it, five records of the rule leave these numbers at the place itself. -/
theorem five_records_of_the_rule_after_a_making_one_place_off_seen_from_the_first_axis (p : V3) (a b c d : ℤ) :
    tickField 0 (tickField 2 (tickField 1 (tickField 0 (tickField 2
        (onlyAt (ahead 1 p) ⟨a, b, 0, 0⟩))))) p = ⟨2 * b, -(2 * a), -(2 * a), -(2 * b)⟩ ∧
      tickField 0 (tickField 2 (tickField 1 (tickField 0 (tickField 2
        (onlyAt (behind 1 p) ⟨0, 0, c, d⟩))))) p = ⟨2 * d, -(2 * c), 2 * c, 2 * d⟩ := by
  constructor
  · ext
    all_goals
      simp only [tickField, onlyAt, MarkWorld.relay, ahead_zero, ahead_one, ahead_two, behind_zero,
        behind_one, behind_two, V3.mk.injEq]
      simp (disch := omega) only [if_neg, sub_add_cancel, add_sub_cancel_right, and_self, if_true]
      ring
  · ext
    all_goals
      simp only [tickField, onlyAt, MarkWorld.relay, ahead_zero, ahead_one, ahead_two, behind_zero,
        behind_one, behind_two, V3.mk.injEq]
      simp (disch := omega) only [if_neg, sub_add_cancel, add_sub_cancel_right, and_self, if_true]
      ring

/-- The same count for the second axis. -/
theorem five_records_of_the_rule_after_a_making_one_place_off_seen_from_the_second_axis (p : V3) (a b c d : ℤ) :
    tickField 1 (tickField 0 (tickField 2 (tickField 1 (tickField 0
        (onlyAt (ahead 2 p) ⟨a, b, 0, 0⟩))))) p = ⟨2 * b, -(2 * a), -(2 * a), -(2 * b)⟩ ∧
      tickField 1 (tickField 0 (tickField 2 (tickField 1 (tickField 0
        (onlyAt (behind 2 p) ⟨0, 0, c, d⟩))))) p = ⟨2 * d, -(2 * c), 2 * c, 2 * d⟩ := by
  constructor
  · ext
    all_goals
      simp only [tickField, onlyAt, MarkWorld.relay, ahead_zero, ahead_one, ahead_two, behind_zero,
        behind_one, behind_two, V3.mk.injEq]
      simp (disch := omega) only [if_neg, sub_add_cancel, add_sub_cancel_right, and_self, if_true]
      ring
  · ext
    all_goals
      simp only [tickField, onlyAt, MarkWorld.relay, ahead_zero, ahead_one, ahead_two, behind_zero,
        behind_one, behind_two, V3.mk.injEq]
      simp (disch := omega) only [if_neg, sub_add_cancel, add_sub_cancel_right, and_self, if_true]
      ring

/-- The same count for the third axis. -/
theorem five_records_of_the_rule_after_a_making_one_place_off_seen_from_the_third_axis (p : V3) (a b c d : ℤ) :
    tickField 2 (tickField 1 (tickField 0 (tickField 2 (tickField 1
        (onlyAt (ahead 0 p) ⟨a, b, 0, 0⟩))))) p = ⟨2 * b, -(2 * a), -(2 * a), -(2 * b)⟩ ∧
      tickField 2 (tickField 1 (tickField 0 (tickField 2 (tickField 1
        (onlyAt (behind 0 p) ⟨0, 0, c, d⟩))))) p = ⟨2 * d, -(2 * c), 2 * c, 2 * d⟩ := by
  constructor
  · ext
    all_goals
      simp only [tickField, onlyAt, MarkWorld.relay, ahead_zero, ahead_one, ahead_two, behind_zero,
        behind_one, behind_two, V3.mk.injEq]
      simp (disch := omega) only [if_neg, sub_add_cancel, add_sub_cancel_right, and_self, if_true]
      ring
  · ext
    all_goals
      simp only [tickField, onlyAt, MarkWorld.relay, ahead_zero, ahead_one, ahead_two, behind_zero,
        behind_one, behind_two, V3.mk.injEq]
      simp (disch := omega) only [if_neg, sub_add_cancel, add_sub_cancel_right, and_self, if_true]
      ring

/-- The count for every axis. -/
theorem five_records_of_the_rule_after_a_making_one_place_ahead_or_behind (g : Fin 3) (p : V3)
    (a b c d : ℤ) :
    tickField (g + 1 + 1 + 1) (tickField (g + 1 + 1) (tickField (g + 1) (tickField (g + 1 + 1 + 1)
        (tickField (g + 1 + 1) (onlyAt (ahead (g + 1) p) ⟨a, b, 0, 0⟩))))) p =
        ⟨2 * b, -(2 * a), -(2 * a), -(2 * b)⟩ ∧
      tickField (g + 1 + 1 + 1) (tickField (g + 1 + 1) (tickField (g + 1) (tickField (g + 1 + 1 + 1)
        (tickField (g + 1 + 1) (onlyAt (behind (g + 1) p) ⟨0, 0, c, d⟩))))) p =
        ⟨2 * d, -(2 * c), 2 * c, 2 * d⟩ := by
  rcases every_axis g with rfl | rfl | rfl
  · exact five_records_of_the_rule_after_a_making_one_place_off_seen_from_the_first_axis p a b c d
  · exact five_records_of_the_rule_after_a_making_one_place_off_seen_from_the_second_axis p a b c d
  · exact five_records_of_the_rule_after_a_making_one_place_off_seen_from_the_third_axis p a b c d

/-- Three turns of the axis come back to it. -/
theorem three_turns_of_the_axis_come_back_to_it (g : Fin 3) : g + 1 + 1 + 1 = g := by
  revert g
  decide

/-- After each strike, three records of the rule leave both sides of the first mark open at the held place. -/
theorem after_each_strike_three_records_of_the_rule_leave_both_sides_open_at_the_held_place
    (g : Fin 3) (p : V3) (s : Bool) (x : St) (hx : WhollyAt p s x.2) :
    ∀ t ∈ strikes g p, ∀ u : Bool, MarkWorld.SideOpen u
      ((act (Fr.tick (g + 1 + 1)) (act (Fr.tick (g + 1)) (act (Fr.tick g) (t x)))).2 p) := by
  obtain ⟨hA, hB⟩ :=
    from_a_way_wholly_at_a_place_on_a_side_after_a_record_of_the_rule_it_can_be_made_ahead_and_behind
      g p s x hx
  intro t ht u
  rcases ht with rfl | ht
  · have ev := (five_records_of_the_rule_after_a_making_one_place_ahead_or_behind g p
      ((act (Fr.tick g) x).2 (ahead (g + 1) p)).r ((act (Fr.tick g) x).2 (ahead (g + 1) p)).x 0 0).1
    refine (congrArg (MarkWorld.SideOpen u) ev).mpr ?_
    have hA' : ((act (Fr.tick g) x).2 (ahead (g + 1) p)).r ≠ 0 ∨
        ((act (Fr.tick g) x).2 (ahead (g + 1) p)).x ≠ 0 := hA
    cases u
    · show -(2 * ((act (Fr.tick g) x).2 (ahead (g + 1) p)).r) ≠ 0 ∨
        -(2 * ((act (Fr.tick g) x).2 (ahead (g + 1) p)).x) ≠ 0
      omega
    · show 2 * ((act (Fr.tick g) x).2 (ahead (g + 1) p)).x ≠ 0 ∨
        -(2 * ((act (Fr.tick g) x).2 (ahead (g + 1) p)).r) ≠ 0
      omega
  · have ht' : t = afterAStrike g (behind (g + 1) p) false := ht
    subst ht'
    have ev := (five_records_of_the_rule_after_a_making_one_place_ahead_or_behind g p 0 0
      ((act (Fr.tick g) x).2 (behind (g + 1) p)).y ((act (Fr.tick g) x).2 (behind (g + 1) p)).z).2
    refine (congrArg (MarkWorld.SideOpen u) ev).mpr ?_
    have hB' : ((act (Fr.tick g) x).2 (behind (g + 1) p)).y ≠ 0 ∨
        ((act (Fr.tick g) x).2 (behind (g + 1) p)).z ≠ 0 := hB
    cases u
    · show 2 * ((act (Fr.tick g) x).2 (behind (g + 1) p)).y ≠ 0 ∨
        2 * ((act (Fr.tick g) x).2 (behind (g + 1) p)).z ≠ 0
      omega
    · show 2 * ((act (Fr.tick g) x).2 (behind (g + 1) p)).z ≠ 0 ∨
        -(2 * ((act (Fr.tick g) x).2 (behind (g + 1) p)).y) ≠ 0
      omega

/-- THE HINGE IS NOT EMPTY. After each strike the answer runs: three records of the rule and the making of the
held side at its place. It leaves the way wholly at its place on its side. -/
theorem the_answer_runs_after_each_strike_and_brings_the_way_back_wholly_to_its_place_on_its_side
    (g : Fin 3) (p : V3) (s : Bool) (x : St) (hx : WhollyAt p s x.2) :
    ∀ t ∈ strikes g p, Executes step (answerWord g p s) (t x) (afterTheAnswer g p s (t x)) ∧
      WhollyAt p s (afterTheAnswer g p s (t x)).2 := by
  intro t ht
  have ho := after_each_strike_three_records_of_the_rule_leave_both_sides_open_at_the_held_place
    g p s x hx t ht s
  exact ⟨⟨_, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩, _, ⟨ho, rfl⟩, rfl⟩,
    after_a_making_that_side_at_that_place_and_no_side_anywhere_else p _ s _ ho⟩

/-- The answer keeps the record of the held side at its place, and no other. -/
theorem the_answer_keeps_exactly_the_record_of_the_held_side_at_its_place (g : Fin 3) (p : V3)
    (s : Bool) :
    keptByFragments (Rec := fun _ => Rc) keptFrag g (answerWord g p s) = {(p, g, s)} := by
  show (∅ : Finset Rc) ∪ (∅ ∪ (∅ ∪ ({(p, g + 1 + 1 + 1, s)} ∪ ∅))) = {(p, g, s)}
  rw [three_turns_of_the_axis_come_back_to_it g]
  simp

/-- So the answer maintains the way at its place on its side against both strikes. -/
theorem the_answer_maintains_the_way_at_its_place_on_its_side_against_both_strikes (g : Fin 3)
    (p : V3) (s : Bool) :
    APFPaper1.Enforce.MaintainsAgainst (strikes g p) (fun x : St => WhollyAt p s x.2)
      (isWhollyAt p s) (fun t x => afterTheAnswer g p s (t x)) := by
  intro t ht x hx
  exact ((the_reading_is_true_exactly_where_the_way_is_wholly_at_the_place_on_the_side p s _).mpr
    (the_answer_runs_after_each_strike_and_brings_the_way_back_wholly_to_its_place_on_its_side
      g p s x hx t ht).2).trans
    ((the_reading_is_true_exactly_where_the_way_is_wholly_at_the_place_on_the_side p s x).mpr hx).symm

end APFSib.GridHingeThm

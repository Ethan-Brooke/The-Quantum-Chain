/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-02; not gated, not reviewed)
name: APFSib_on_the_grid_with_two_ways_what_holds_the_first_way_at_a_place_on_a_side_without_the_second_way_or_the_pair_keeps_its_record_and_with_a_tie_the_second_ways_making_stands_in
title: On the grid with two ways and the mark of the pair: what holds the first way at a place on a side, drawing on
 neither the second way nor the pair, keeps the first way's record. With a tie the second way's making stands in.
 And two makings, one by each way, hold the pair's own side with no record of the pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-02 13:20 Pacific: "proceed". CONSULTED FIRST. The builder's grid with the
 tie, his two ways on the grid and his mark of the pair. His result of 2026-11-18 that a record of the rule sends
 different fields to different fields, used in the ninth statement. His file on the mark of the pair of
 2026-11-18, where a gain by a way and a gain of the pair's mark come to the same in either order; the word of
 the last statement here and its bill were not found on file. This seat's row 290, whose argument and shape
 statements 5 to 7, 21 and 26 follow with a second way beside.
status: PROVED, from the files named. The grid with the tie is SUPPLIED. Its bill is its own. That what is held is
 the first way wholly at a place on a side, that the perturbations are its two makings on its next mark, and that
 an answer is a word from the context back to it, are typing CHOICES of this seat and are not ruled. No form of an
 input is typed or proposed.
statement: in words, by number in the order of the file.
 1 to 4. Bookkeeping, and the first way's record of the rule by its two parts: the part with the axis arrives
    from the place behind and the part against it from the place ahead.
 5 to 7. That record moves the first way's far end up and its near end down, and after it both its sides are
    open somewhere.
 8 to 13. The second way's record of the rule keeps the first way's two ends and leaves where it can be found.
 14 to 20. What a making by the first way leaves has both ends and is wholly at its place on its side; where both
    sides are open it is not wholly anywhere; and the reading by where it can be found.
 21. THE LEMMA, for a word whose records are all the first way's
    (a_word_that_draws_on_neither_the_second_way_nor_the_pair_leaves_both_sides_open_or_ends_on_a_making_or_moves_the_first_way_nowhere).
 22 to 25. The reading; both strikes run; a strike that runs leaves both ends and both sides open; some state
    is wholly at each place on each side.
 26. THE HINGE HERE
    (on_the_grid_with_two_ways_what_holds_the_first_way_at_a_place_on_a_side_and_draws_on_neither_the_second_nor_the_pair_keeps_its_record).
 27. THE LIMIT (with_a_tie_a_making_by_the_second_way_leaves_the_first_wholly_on_a_side). With a tie, the second way's making
    leaves the first wholly on a side and keeps none of the first way's records.
 28. THE PAIR'S OWN SIDE (two_makings_one_by_each_way_leave_the_pair_wholly_on_its_side_opposed). Two makings, one by each
    way, hold the pair's side and keep no record of the pair.
note: Statement 26 asks that the answer's records be all the first way's. Statement 27 shows the lemma under it is
 false without that; it does not show that the hinge itself is false without it, and that is not typed either
 way. That some word does maintain is not typed here; row 290 has it for one way. The marks' fragments and the
 coupled step of the one world are not among these words. Nothing here says the hinge follows from the six
 inputs. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_OnTheGridWithTwoWaysTheFirstWaysTwoPartsItsTwoEndsBothItsSidesOpenWhollyAtAPlaceOnASideAndAStrikeOnItsNextMark
import Definitions.Def_APFPaper1_Enforce_MaintainsAgainst
import Theorems.Thm_APFSib_on_the_grid_after_a_making_no_word_that_keeps_no_record_brings_a_way_back_to_one_place_on_one_side_so_what_holds_it_there_against_a_making_on_the_next_mark_keeps_its_record
import Theorems.Thm_APFPaper6_a_mark_of_the_pair_ties_two_ways_and_the_rule_carries_them_apart

set_option autoImplicit false

namespace APFSib.PairHingeThm

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6 APFSib.GridHinge APFSib.PairHinge

/-- A number is nought exactly when its four parts are. -/
theorem a_number_is_nought_iff (q : Num4) :
    q = ⟨0, 0, 0, 0⟩ ↔ q.r = 0 ∧ q.x = 0 ∧ q.y = 0 ∧ q.z = 0 :=
  ⟨fun h => by rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩, fun h => Num4.ext h.1 h.2.1 h.2.2.1 h.2.2.2⟩

/-- The two parts of nothing are nothing. -/
theorem the_two_parts_of_nothing_are_nothing :
    cWith TwoWaysGrid.zeroJ = ⟨0, 0, 0, 0⟩ ∧ cAgainst TwoWaysGrid.zeroJ = ⟨0, 0, 0, 0⟩ :=
  ⟨by ext <;> simp [cWith, TwoWaysGrid.zeroJ], by ext <;> simp [cAgainst, TwoWaysGrid.zeroJ]⟩

/-- A joint in which the first way is wholly on one side has, along the first way's next axis, a part with it and
a part against it. -/
theorem a_joint_wholly_on_one_side_of_the_first_way_has_both_parts_along_its_next_axis
    (J : TwoWays.Joint2)
    (h : (J.1 ≠ ⟨0, 0, 0, 0⟩ ∧ J.2 = ⟨0, 0, 0, 0⟩) ∨ (J.1 = ⟨0, 0, 0, 0⟩ ∧ J.2 ≠ ⟨0, 0, 0, 0⟩)) :
    cWith J ≠ ⟨0, 0, 0, 0⟩ ∧ cAgainst J ≠ ⟨0, 0, 0, 0⟩ := by
  simp only [Ne, a_number_is_nought_iff] at h ⊢
  show ¬(J.1.r - J.2.x = 0 ∧ J.1.x + J.2.r = 0 ∧ J.1.y - J.2.z = 0 ∧ J.1.z + J.2.y = 0) ∧
    ¬(J.1.r + J.2.x = 0 ∧ J.1.x - J.2.r = 0 ∧ J.1.y + J.2.z = 0 ∧ J.1.z - J.2.y = 0)
  omega

/-- The first way's record of the rule, at a pair of places: the part with the axis arrives from the place behind
and the part against it from the place ahead. -/
theorem a_record_of_the_rule_for_the_first_way_by_its_two_parts (k : Fin 3) (Ψ : TwoWaysGrid.JField)
    (p q : V3) :
    TwoWaysGrid.tickFirst k Ψ p q =
      (cWith (Ψ (MarkGrid.behind k p) q), cAgainst (Ψ (MarkGrid.ahead k p) q)) := by
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp [TwoWaysGrid.tickFirst, TwoWaysGrid.swapJ, MarkGrid.tickField, MarkWorld.relay, cWith, cAgainst]


/-- The first way's record of the rule moves its far end one level up, and its side with the axis is open there. -/
theorem the_first_ways_record_of_the_rule_moves_its_far_end_one_level_up_and_its_side_with_the_axis_is_open_there (k : Fin 3) (Ψ : TwoWaysGrid.JField) (M : ℤ) (h : FarEnd1 Ψ M) :
    FarEnd1 (TwoWaysGrid.tickFirst k Ψ) (M + 1) ∧
      ∃ p : V3, TwoWaysGrid.openFirstAt p true (TwoWaysGrid.tickFirst k Ψ) := by
  obtain ⟨hz, p, q, hp, hc⟩ := h
  have e : TwoWaysGrid.tickFirst k Ψ (MarkGrid.ahead k p) q = (cWith (Ψ p q), ⟨0, 0, 0, 0⟩) := by
    rw [a_record_of_the_rule_for_the_first_way_by_its_two_parts,
      MarkGrid.the_place_behind_the_place_ahead,
      hz (MarkGrid.ahead k (MarkGrid.ahead k p)) q (by
        rw [APFSib.GridHingeThm.the_place_ahead_is_one_level_up, APFSib.GridHingeThm.the_place_ahead_is_one_level_up, hp]
        omega),
      the_two_parts_of_nothing_are_nothing.2]
  refine ⟨⟨fun p' q' hp' => ?_, MarkGrid.ahead k p, q,
    by rw [APFSib.GridHingeThm.the_place_ahead_is_one_level_up, hp], ?_⟩, MarkGrid.ahead k p, q, ?_⟩
  · rw [a_record_of_the_rule_for_the_first_way_by_its_two_parts,
      hz (MarkGrid.behind k p') q' (by rw [APFSib.GridHingeThm.the_place_behind_is_one_level_down]; omega),
      hz (MarkGrid.ahead k p') q' (by rw [APFSib.GridHingeThm.the_place_ahead_is_one_level_up]; omega),
      the_two_parts_of_nothing_are_nothing.1, the_two_parts_of_nothing_are_nothing.2]
    rfl
  · rw [e]
    exact (a_joint_wholly_on_one_side_of_the_first_way_has_both_parts_along_its_next_axis _
      (Or.inl ⟨hc, rfl⟩)).1
  · show (TwoWaysGrid.tickFirst k Ψ (MarkGrid.ahead k p) q).1 ≠ ⟨0, 0, 0, 0⟩
    rw [e]
    exact hc

/-- It moves its near end one level down, and its side against the axis is open there. -/
theorem the_first_ways_record_of_the_rule_moves_its_near_end_one_level_down_and_its_side_against_the_axis_is_open_there (k : Fin 3) (Ψ : TwoWaysGrid.JField) (m : ℤ) (h : NearEnd1 Ψ m) :
    NearEnd1 (TwoWaysGrid.tickFirst k Ψ) (m - 1) ∧
      ∃ p : V3, TwoWaysGrid.openFirstAt p false (TwoWaysGrid.tickFirst k Ψ) := by
  obtain ⟨hz, p, q, hp, hc⟩ := h
  have e : TwoWaysGrid.tickFirst k Ψ (MarkGrid.behind k p) q = (⟨0, 0, 0, 0⟩, cAgainst (Ψ p q)) := by
    rw [a_record_of_the_rule_for_the_first_way_by_its_two_parts,
      MarkGrid.the_place_ahead_of_the_place_behind,
      hz (MarkGrid.behind k (MarkGrid.behind k p)) q (by
        rw [APFSib.GridHingeThm.the_place_behind_is_one_level_down,
          APFSib.GridHingeThm.the_place_behind_is_one_level_down, hp]
        omega),
      the_two_parts_of_nothing_are_nothing.1]
  refine ⟨⟨fun p' q' hp' => ?_, MarkGrid.behind k p, q,
    by rw [APFSib.GridHingeThm.the_place_behind_is_one_level_down, hp], ?_⟩, MarkGrid.behind k p, q, ?_⟩
  · rw [a_record_of_the_rule_for_the_first_way_by_its_two_parts,
      hz (MarkGrid.behind k p') q' (by rw [APFSib.GridHingeThm.the_place_behind_is_one_level_down]; omega),
      hz (MarkGrid.ahead k p') q' (by rw [APFSib.GridHingeThm.the_place_ahead_is_one_level_up]; omega),
      the_two_parts_of_nothing_are_nothing.1, the_two_parts_of_nothing_are_nothing.2]
    rfl
  · rw [e]
    exact (a_joint_wholly_on_one_side_of_the_first_way_has_both_parts_along_its_next_axis _
      (Or.inr ⟨rfl, hc⟩)).2
  · show (TwoWaysGrid.tickFirst k Ψ (MarkGrid.behind k p) q).2 ≠ ⟨0, 0, 0, 0⟩
    rw [e]
    exact hc

/-- After the first way's record of the rule both ends stay and both its sides are open somewhere. -/
theorem after_the_first_ways_record_of_the_rule_both_ends_stay_and_both_its_sides_are_open (k : Fin 3) (Ψ : TwoWaysGrid.JField) (h : HasEnds1 Ψ) :
    HasEnds1 (TwoWaysGrid.tickFirst k Ψ) ∧ BothOpen1 (TwoWaysGrid.tickFirst k Ψ) := by
  obtain ⟨M, m, hM, hm⟩ := h
  obtain ⟨f1, f2⟩ := the_first_ways_record_of_the_rule_moves_its_far_end_one_level_up_and_its_side_with_the_axis_is_open_there k Ψ M hM
  obtain ⟨n1, n2⟩ := the_first_ways_record_of_the_rule_moves_its_near_end_one_level_down_and_its_side_against_the_axis_is_open_there k Ψ m hm
  exact ⟨⟨M + 1, m - 1, f1, n1⟩, f2, n2⟩

/-- A record of the rule of nothing is nothing. -/
theorem a_record_of_the_rule_of_nothing_is_nothing (k : Fin 3) :
    MarkGrid.tickField k (fun _ => (⟨0, 0, 0, 0⟩ : Num4)) = fun _ => ⟨0, 0, 0, 0⟩ := by
  funext p
  ext <;> simp [MarkGrid.tickField, MarkWorld.relay]

/-- A record of the rule leaves something somewhere exactly when there was something somewhere. By the builder's
result that it sends different fields to different fields. -/
theorem a_record_of_the_rule_leaves_something_exactly_where_there_was_something (k : Fin 3) (φ : V3 → Num4) :
    (∃ q : V3, MarkGrid.tickField k φ q ≠ ⟨0, 0, 0, 0⟩) ↔ ∃ q : V3, φ q ≠ ⟨0, 0, 0, 0⟩ := by
  constructor
  · rintro ⟨q, hq⟩
    by_contra hn
    have e : φ = fun _ => ⟨0, 0, 0, 0⟩ := funext fun q' => by
      by_contra h
      exact hn ⟨q', h⟩
    rw [e, a_record_of_the_rule_of_nothing_is_nothing] at hq
    exact hq rfl
  · rintro ⟨q, hq⟩
    by_contra hn
    have e : MarkGrid.tickField k φ = fun _ => ⟨0, 0, 0, 0⟩ := funext fun q' => by
      by_contra h
      exact hn ⟨q', h⟩
    have e2 : φ = fun _ => ⟨0, 0, 0, 0⟩ :=
      MarkGrid.a_record_of_the_rule_sends_different_fields_to_different_fields k
        (e.trans (a_record_of_the_rule_of_nothing_is_nothing k).symm)
    exact hq (congrFun e2 q)

/-- The second way's record of the rule acts on each of the first way's two parts as on a field of the second
way's places. -/
theorem the_second_ways_record_of_the_rule_acts_on_the_first_ways_two_parts_as_on_a_field (k : Fin 3) (Ψ : TwoWaysGrid.JField) (p q : V3) :
    cWith (TwoWaysGrid.tickSecond k Ψ p q) = MarkGrid.tickField k (fun q' => cWith (Ψ p q')) q ∧
      cAgainst (TwoWaysGrid.tickSecond k Ψ p q) =
        MarkGrid.tickField k (fun q' => cAgainst (Ψ p q')) q := by
  constructor <;> ext <;>
    simp [TwoWaysGrid.tickSecond, MarkGrid.tickField, MarkWorld.relay, cWith, cAgainst] <;> ring

/-- Where the first way holds nothing at a place, the second way's record of the rule leaves nothing there. -/
theorem the_second_ways_record_of_the_rule_leaves_nothing_where_the_first_way_is_not (k : Fin 3) (Ψ : TwoWaysGrid.JField) (p : V3)
    (h : ∀ q' : V3, Ψ p q' = TwoWaysGrid.zeroJ) (q : V3) :
    TwoWaysGrid.tickSecond k Ψ p q = TwoWaysGrid.zeroJ := by
  have e1 : (fun q' => (Ψ p q').1) = fun _ => (⟨0, 0, 0, 0⟩ : Num4) := funext fun q' => by
    rw [h q']
    rfl
  have e2 : (fun q' => (Ψ p q').2) = fun _ => (⟨0, 0, 0, 0⟩ : Num4) := funext fun q' => by
    rw [h q']
    rfl
  show (MarkGrid.tickField k (fun q' => (Ψ p q').1) q, MarkGrid.tickField k (fun q' => (Ψ p q').2) q) =
    TwoWaysGrid.zeroJ
  rw [e1, e2, a_record_of_the_rule_of_nothing_is_nothing]
  rfl

/-- The second way's record of the rule keeps the first way's two ends. -/
theorem the_second_ways_record_of_the_rule_keeps_the_first_ways_two_ends (k : Fin 3) (Ψ : TwoWaysGrid.JField) (h : HasEnds1 Ψ) :
    HasEnds1 (TwoWaysGrid.tickSecond k Ψ) := by
  obtain ⟨M, m, ⟨hz, p, q, hp, hc⟩, ⟨hz', p', q', hp', hc'⟩⟩ := h
  obtain ⟨q1, h1⟩ := (a_record_of_the_rule_leaves_something_exactly_where_there_was_something k (fun q0 => cWith (Ψ p q0))).mpr ⟨q, hc⟩
  obtain ⟨q2, h2⟩ := (a_record_of_the_rule_leaves_something_exactly_where_there_was_something k (fun q0 => cAgainst (Ψ p' q0))).mpr ⟨q', hc'⟩
  exact ⟨M, m,
    ⟨fun p0 q0 hp0 => the_second_ways_record_of_the_rule_leaves_nothing_where_the_first_way_is_not k Ψ p0 (fun q'' => hz p0 q'' hp0) q0, p, q1, hp,
      by rw [(the_second_ways_record_of_the_rule_acts_on_the_first_ways_two_parts_as_on_a_field k Ψ p q1).1]; exact h1⟩,
    ⟨fun p0 q0 hp0 => the_second_ways_record_of_the_rule_leaves_nothing_where_the_first_way_is_not k Ψ p0 (fun q'' => hz' p0 q'' hp0) q0, p', q2, hp',
      by rw [(the_second_ways_record_of_the_rule_acts_on_the_first_ways_two_parts_as_on_a_field k Ψ p' q2).2]; exact h2⟩⟩

/-- The second way's record of the rule leaves where, and on which side, the first way can be found. -/
theorem the_second_ways_record_of_the_rule_leaves_where_the_first_way_can_be_found (k : Fin 3) (Ψ : TwoWaysGrid.JField) (p : V3) (s : Bool) :
    TwoWaysGrid.openFirstAt p s (TwoWaysGrid.tickSecond k Ψ) ↔ TwoWaysGrid.openFirstAt p s Ψ := by
  cases s
  · exact a_record_of_the_rule_leaves_something_exactly_where_there_was_something k (fun q' => (Ψ p q').2)
  · exact a_record_of_the_rule_leaves_something_exactly_where_there_was_something k (fun q' => (Ψ p q').1)

/-- What a making by the first way leaves has both ends. -/
theorem what_a_making_by_the_first_way_leaves_has_both_ends (c : TiedGrid.Ctx) (p : V3) (s : Bool) (x : TiedGrid.St)
    (ho : TwoWaysGrid.openFirstAt p s x.2) : HasEnds1 (TiedGrid.made c true p s x).2 := by
  obtain ⟨q, hq⟩ := ho
  have e : (TiedGrid.made c true p s x).2 p q = TwoWays.gainFirst s (x.2 p q) := if_pos rfl
  have hz : ∀ p' q' : V3, p' ≠ p → (TiedGrid.made c true p s x).2 p' q' = TwoWaysGrid.zeroJ :=
    fun p' q' h => if_neg h
  have hb : cWith ((TiedGrid.made c true p s x).2 p q) ≠ ⟨0, 0, 0, 0⟩ ∧
      cAgainst ((TiedGrid.made c true p s x).2 p q) ≠ ⟨0, 0, 0, 0⟩ := by
    rw [e]
    cases s
    · exact a_joint_wholly_on_one_side_of_the_first_way_has_both_parts_along_its_next_axis _
        (Or.inr ⟨rfl, hq⟩)
    · exact a_joint_wholly_on_one_side_of_the_first_way_has_both_parts_along_its_next_axis _
        (Or.inl ⟨hq, rfl⟩)
  exact ⟨level p, level p,
    ⟨fun p' q' hp' => hz p' q' (fun h => by rw [h] at hp'; exact lt_irrefl _ hp'), p, q, rfl, hb.1⟩,
    ⟨fun p' q' hp' => hz p' q' (fun h => by rw [h] at hp'; exact lt_irrefl _ hp'), p, q, rfl, hb.2⟩⟩

/-- A making by the first way leaves it wholly at its place on its side. -/
theorem a_making_by_the_first_way_leaves_it_wholly_at_its_place_on_its_side (c : TiedGrid.Ctx) (p : V3) (s : Bool) (x : TiedGrid.St)
    (ho : TwoWaysGrid.openFirstAt p s x.2) : WhollyAt1 p s (TiedGrid.made c true p s x).2 := by
  obtain ⟨q, hq⟩ := ho
  have e : ∀ q' : V3, (TiedGrid.made c true p s x).2 p q' = TwoWays.gainFirst s (x.2 p q') :=
    fun q' => if_pos rfl
  refine ⟨⟨q, ?_⟩, ?_, ?_⟩
  · show TwoWays.firstOpen s ((TiedGrid.made c true p s x).2 p q)
    rw [e]
    cases s
    · exact hq
    · exact hq
  · rintro ⟨q', hq'⟩
    have hq'' : TwoWays.firstOpen (!s) ((TiedGrid.made c true p s x).2 p q') := hq'
    rw [e] at hq''
    cases s
    · exact hq'' rfl
    · exact hq'' rfl
  · rintro p' hp' t ⟨q', hq'⟩
    have hq'' : TwoWays.firstOpen t ((TiedGrid.made c true p s x).2 p' q') := hq'
    rw [show (TiedGrid.made c true p s x).2 p' q' = TwoWaysGrid.zeroJ from if_neg hp'] at hq''
    cases t
    · exact hq'' rfl
    · exact hq'' rfl

/-- Where both its sides are open somewhere, the first way is not wholly at a place on a side. -/
theorem where_both_sides_are_open_the_first_way_is_not_wholly_at_a_place_on_a_side (p : V3) (s : Bool) (Ψ : TwoWaysGrid.JField) (h : BothOpen1 Ψ) :
    ¬ WhollyAt1 p s Ψ := by
  rintro ⟨_, h2, h3⟩
  have key : ∃ p' : V3, TwoWaysGrid.openFirstAt p' (!s) Ψ := by
    cases s
    · exact h.1
    · exact h.2
  obtain ⟨p', hp'⟩ := key
  by_cases e : p' = p
  · rw [e] at hp'
    exact h2 hp'
  · exact h3 p' e _ hp'

/-- The first way wholly at a place on a side is at no other. -/
theorem the_first_way_wholly_at_a_place_on_a_side_is_at_no_other (p p' : V3) (s s' : Bool) (Ψ : TwoWaysGrid.JField) (h : WhollyAt1 p s Ψ)
    (h' : WhollyAt1 p' s' Ψ) : p' = p ∧ s' = s := by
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

/-- Being wholly at a place on a side is read off where the first way can be found. -/
theorem wholly_at_a_place_on_a_side_is_read_off_where_the_first_way_can_be_found (Ψ Ψ' : TwoWaysGrid.JField)
    (h : ∀ (p : V3) (s : Bool), TwoWaysGrid.openFirstAt p s Ψ' ↔ TwoWaysGrid.openFirstAt p s Ψ)
    (p : V3) (s : Bool) (hw : WhollyAt1 p s Ψ) : WhollyAt1 p s Ψ' :=
  ⟨(h p s).mpr hw.1, fun h1 => hw.2.1 ((h p (!s)).mp h1),
    fun p' hp' t h1 => hw.2.2 p' hp' t ((h p' t).mp h1)⟩

/-- So is having both sides open. -/
theorem both_sides_open_is_read_off_where_the_first_way_can_be_found (Ψ Ψ' : TwoWaysGrid.JField)
    (h : ∀ (p : V3) (s : Bool), TwoWaysGrid.openFirstAt p s Ψ' ↔ TwoWaysGrid.openFirstAt p s Ψ)
    (hb : BothOpen1 Ψ) : BothOpen1 Ψ' := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hb
  exact ⟨⟨p, (h p true).mpr hp⟩, ⟨q, (h q false).mpr hq⟩⟩

/-- The first way's record names the first way's axis only. -/
theorem the_first_ways_record_names_its_own_axis_only (c c' : TiedGrid.Ctx) (p : V3) (s : Bool) (h : c.1 = c'.1) :
    TiedGrid.wayRec true c p s = TiedGrid.wayRec true c' p s := by
  show (Sum.inl (true, p, c.1, s) : TiedGrid.Rc) = Sum.inl (true, p, c'.1, s)
  rw [h]

/-- THE LEMMA. Take a word whose records are all the first way's, run from a field with both ends. The second
way's records of the rule may be among its fragments. It leaves both sides of the first way's present mark open.
Or it keeps the record of a making by the first way of its present mark and leaves it wholly at that place on
that side. Or it leaves where the first way can be found, and its mark, as they were. -/
theorem a_word_that_draws_on_neither_the_second_way_nor_the_pair_leaves_both_sides_open_or_ends_on_a_making_or_moves_the_first_way_nowhere (c0 : TiedGrid.Ctx) {h k : TiedGrid.Ctx} (W : Word TiedGrid.Fr h k) :
    ∀ x y : TiedGrid.St, Executes TiedGrid.step W x y → HasEnds1 x.2 →
      (∀ r ∈ keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag c0 W,
        ∃ (c' : TiedGrid.Ctx) (p : V3) (s : Bool), r = TiedGrid.wayRec true c' p s) →
      BothOpen1 y.2 ∨
        (∃ (p : V3) (s : Bool),
          TiedGrid.wayRec true k p s ∈
            keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag c0 W ∧ WhollyAt1 p s y.2) ∨
          ((∀ (p : V3) (s : Bool),
            TwoWaysGrid.openFirstAt p s y.2 ↔ TwoWaysGrid.openFirstAt p s x.2) ∧ h.1 = k.1) := by
  induction W with
  | nil g =>
      intro x y he _ _
      have e : x = y := he
      subst e
      exact Or.inr (Or.inr ⟨fun _ _ => Iff.rfl, rfl⟩)
  | cons f w ih =>
      intro x y he hx hf
      obtain ⟨z, ⟨hr, hz⟩, hw⟩ := he
      have hf2 : ∀ r ∈ keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag c0 w,
          ∃ (c' : TiedGrid.Ctx) (p : V3) (s : Bool), r = TiedGrid.wayRec true c' p s :=
        fun r hr' => hf r (Finset.mem_union_right _ hr')
      cases f with
      | rd w' p s =>
          subst hz
          rcases ih _ y hw hx hf2 with h1 | ⟨p', s', hm, hwh⟩ | ⟨e1, e2⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨p', s', Finset.mem_union_right _ hm, hwh⟩)
          · exact Or.inr (Or.inr ⟨e1, e2⟩)
      | rdPair p u =>
          subst hz
          rcases ih _ y hw hx hf2 with h1 | ⟨p', s', hm, hwh⟩ | ⟨e1, e2⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨p', s', Finset.mem_union_right _ hm, hwh⟩)
          · exact Or.inr (Or.inr ⟨e1, e2⟩)
      | mk w' p s =>
          cases w' with
          | false =>
              obtain ⟨c', p', s', e⟩ :=
                hf _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
              exact absurd e (by simp [TiedGrid.wayRec, TwoWaysGrid.recAt])
          | true =>
              subst hz
              rcases ih _ y hw (what_a_making_by_the_first_way_leaves_has_both_ends _ p s x hr) hf2 with
                h1 | ⟨p', s', hm, hwh⟩ | ⟨e1, e2⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl ⟨p', s', Finset.mem_union_right _ hm, hwh⟩)
              · refine Or.inr (Or.inl ⟨p, s, Finset.mem_union_left _ ?_,
                  wholly_at_a_place_on_a_side_is_read_off_where_the_first_way_can_be_found _ _ e1 p s (a_making_by_the_first_way_leaves_it_wholly_at_its_place_on_its_side _ p s x hr)⟩)
                rw [← the_first_ways_record_names_its_own_axis_only _ _ p s e2]
                exact Finset.mem_singleton_self _
      | mkPair p u =>
          obtain ⟨c', p', s', e⟩ := hf _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
          exact absurd e (by simp [TiedGrid.wayRec, TiedGrid.pairRec])
      | tick1 =>
          rename_i g0 k0
          subst hz
          have hE := after_the_first_ways_record_of_the_rule_both_ends_stay_and_both_its_sides_are_open (g0.1 + 1) x.2 hx
          rcases ih _ y hw hE.1 hf2 with h1 | ⟨p', s', hm, hwh⟩ | ⟨e1, _⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨p', s', Finset.mem_union_right _ hm, hwh⟩)
          · exact Or.inl (both_sides_open_is_read_off_where_the_first_way_can_be_found _ _ e1 hE.2)
      | tick2 =>
          rename_i g0 k0
          subst hz
          rcases ih _ y hw (the_second_ways_record_of_the_rule_keeps_the_first_ways_two_ends (g0.2 + 1) x.2 hx) hf2 with
            h1 | ⟨p', s', hm, hwh⟩ | ⟨e1, e2⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨p', s', Finset.mem_union_right _ hm, hwh⟩)
          · exact Or.inr (Or.inr
              ⟨fun p s => (e1 p s).trans (the_second_ways_record_of_the_rule_leaves_where_the_first_way_can_be_found (g0.2 + 1) x.2 p s), e2⟩)


/-- The reading is true exactly where the first way is wholly at the place on the side. -/
theorem the_reading_is_true_exactly_where_the_first_way_is_wholly_at_the_place_on_the_side (p : V3) (s : Bool) (x : TiedGrid.St) :
    isWhollyAt1 p s x = true ↔ WhollyAt1 p s x.2 :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- From the first way wholly at a place on a side, after its record of the rule it can be found one place ahead
on the side with the axis and one place behind on the side against it. So both strikes run. -/
theorem from_the_first_way_wholly_at_a_place_on_a_side_after_its_record_of_the_rule_it_can_be_made_ahead_and_behind (k : Fin 3) (p : V3) (s : Bool) (Ψ : TwoWaysGrid.JField)
    (hx : WhollyAt1 p s Ψ) :
    TwoWaysGrid.openFirstAt (MarkGrid.ahead k p) true (TwoWaysGrid.tickFirst k Ψ) ∧
      TwoWaysGrid.openFirstAt (MarkGrid.behind k p) false (TwoWaysGrid.tickFirst k Ψ) := by
  obtain ⟨⟨q, hq⟩, h2, _⟩ := hx
  have hn : ¬ TwoWays.firstOpen (!s) (Ψ p q) := fun h => h2 ⟨q, h⟩
  have hJ : ((Ψ p q).1 ≠ ⟨0, 0, 0, 0⟩ ∧ (Ψ p q).2 = ⟨0, 0, 0, 0⟩) ∨
      ((Ψ p q).1 = ⟨0, 0, 0, 0⟩ ∧ (Ψ p q).2 ≠ ⟨0, 0, 0, 0⟩) := by
    cases s
    · exact Or.inr ⟨by by_contra h; exact hn h, hq⟩
    · exact Or.inl ⟨hq, by by_contra h; exact hn h⟩
  obtain ⟨a, b⟩ := a_joint_wholly_on_one_side_of_the_first_way_has_both_parts_along_its_next_axis _ hJ
  constructor
  · refine ⟨q, ?_⟩
    show (TwoWaysGrid.tickFirst k Ψ (MarkGrid.ahead k p) q).1 ≠ ⟨0, 0, 0, 0⟩
    rw [a_record_of_the_rule_for_the_first_way_by_its_two_parts,
      MarkGrid.the_place_behind_the_place_ahead]
    exact a
  · refine ⟨q, ?_⟩
    show (TwoWaysGrid.tickFirst k Ψ (MarkGrid.behind k p) q).2 ≠ ⟨0, 0, 0, 0⟩
    rw [a_record_of_the_rule_for_the_first_way_by_its_two_parts,
      MarkGrid.the_place_ahead_of_the_place_behind]
    exact b

/-- A strike on the first way that runs leaves both ends, and both its sides open. -/
theorem a_strike_on_the_first_way_that_runs_leaves_both_ends_and_both_its_sides_open (c : TiedGrid.Ctx) (p' : V3) (t : Bool) (x : TiedGrid.St)
    (ho : TwoWaysGrid.openFirstAt p' t (TiedGrid.act (TiedGrid.Fr.tick1 c) x).2) :
    HasEnds1 (afterAStrike1 c p' t x).2 ∧ BothOpen1 (afterAStrike1 c p' t x).2 := by
  have h0 := what_a_making_by_the_first_way_leaves_has_both_ends (c.1 + 1, c.2) p' t (TiedGrid.act (TiedGrid.Fr.tick1 c) x) ho
  have h1 := after_the_first_ways_record_of_the_rule_both_ends_stay_and_both_its_sides_are_open (c.1 + 1 + 1) _ h0
  exact after_the_first_ways_record_of_the_rule_both_ends_stay_and_both_its_sides_are_open (c.1 + 1 + 1 + 1) _ h1.1

/-- Some state has the first way wholly at each place on each side. -/
theorem some_state_has_the_first_way_wholly_at_each_place_on_each_side (c : TiedGrid.Ctx) (p : V3) (s : Bool) : ∃ x : TiedGrid.St, WhollyAt1 p s x.2 := by
  refine ⟨TiedGrid.made c true p s
    (fun _ => false, TwoWaysGrid.onlyAtJ p p (⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩)),
    a_making_by_the_first_way_leaves_it_wholly_at_its_place_on_its_side c p s _ ⟨p, ?_⟩⟩
  show TwoWays.firstOpen s (TwoWaysGrid.onlyAtJ p p (⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩) p p)
  rw [show TwoWaysGrid.onlyAtJ p p ((⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩) : TwoWays.Joint2) p p =
    (⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩) from if_pos ⟨rfl, rfl⟩]
  cases s
  · exact fun h => absurd (congrArg Num4.r h) one_ne_zero
  · exact fun h => absurd (congrArg Num4.r h) one_ne_zero

/-- THE HINGE HERE. Let each protocol answer a strike by running a word from the context back to it. A protocol
whose records are all the first way's, and that maintains the first way wholly at its place on its side against
the two strikes, keeps the first way's record of that side of that mark at that place. -/
theorem on_the_grid_with_two_ways_what_holds_the_first_way_at_a_place_on_a_side_and_draws_on_neither_the_second_nor_the_pair_keeps_its_record {P : Type*} (c : TiedGrid.Ctx) (p : V3) (s : Bool)
    (word : P → Word TiedGrid.Fr c c)
    (after : P → (TiedGrid.St → TiedGrid.St) → TiedGrid.St → TiedGrid.St)
    (hrun : ∀ pr, ∀ t ∈ strikes1 c p, ∀ x : TiedGrid.St, WhollyAt1 p s x.2 →
      Executes TiedGrid.step (word pr) (t x) (after pr t x)) :
    ∀ pr, (∀ r ∈ keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag c (word pr),
        ∃ (c' : TiedGrid.Ctx) (p' : V3) (s' : Bool), r = TiedGrid.wayRec true c' p' s') →
      APFPaper1.Enforce.MaintainsAgainst (strikes1 c p) (fun x : TiedGrid.St => WhollyAt1 p s x.2)
        (isWhollyAt1 p s) (after pr) →
      TiedGrid.wayRec true c p s ∈
        keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag c (word pr) := by
  intro pr hf hp
  obtain ⟨x0, hx0⟩ := some_state_has_the_first_way_wholly_at_each_place_on_each_side c p s
  have ht : afterAStrike1 c (MarkGrid.ahead (c.1 + 1) p) true ∈ strikes1 c p := Set.mem_insert _ _
  have hm := hp _ ht x0 hx0
  have hy : WhollyAt1 p s (after pr (afterAStrike1 c (MarkGrid.ahead (c.1 + 1) p) true) x0).2 :=
    (the_reading_is_true_exactly_where_the_first_way_is_wholly_at_the_place_on_the_side p s _).mp (hm.trans ((the_reading_is_true_exactly_where_the_first_way_is_wholly_at_the_place_on_the_side p s x0).mpr hx0))
  have hs := a_strike_on_the_first_way_that_runs_leaves_both_ends_and_both_its_sides_open c (MarkGrid.ahead (c.1 + 1) p) true x0
    (from_the_first_way_wholly_at_a_place_on_a_side_after_its_record_of_the_rule_it_can_be_made_ahead_and_behind (c.1 + 1) p s x0.2 hx0).1
  rcases a_word_that_draws_on_neither_the_second_way_nor_the_pair_leaves_both_sides_open_or_ends_on_a_making_or_moves_the_first_way_nowhere c (word pr) _ _ (hrun pr _ ht x0 hx0) hs.1 hf with
    h1 | ⟨p', s', hm', hw'⟩ | ⟨e1, _⟩
  · exact absurd hy (where_both_sides_are_open_the_first_way_is_not_wholly_at_a_place_on_a_side p s _ h1)
  · obtain ⟨rfl, rfl⟩ := the_first_way_wholly_at_a_place_on_a_side_is_at_no_other p p' s s' _ hy hw'
    exact hm'
  · exact absurd hy (where_both_sides_are_open_the_first_way_is_not_wholly_at_a_place_on_a_side p s _ (both_sides_open_is_read_off_where_the_first_way_can_be_found _ _ e1 hs.2))

/-- THE LIMIT. With a tie the other way's making stands in. Take the two ways at one place, alike on their sides.
That field has both ends and both the first way's sides open. A making by the SECOND way runs, leaves the
first way wholly at the place on one side, and keeps the second way's record and none of the first's. So
the lemma is false of words that draw on the second way. -/
theorem with_a_tie_a_making_by_the_second_way_leaves_the_first_wholly_on_a_side (c : TiedGrid.Ctx)
    (p : V3) :
    HasEnds1 (TwoWaysGrid.onlyAtJ p p TwoWays.choiJoint) ∧
      BothOpen1 (TwoWaysGrid.onlyAtJ p p TwoWays.choiJoint) ∧
      TiedGrid.runs (TiedGrid.Fr.mk c false p true)
        ((fun _ => false, TwoWaysGrid.onlyAtJ p p TwoWays.choiJoint) : TiedGrid.St) ∧
      WhollyAt1 p true (TiedGrid.made c false p true
        ((fun _ => false, TwoWaysGrid.onlyAtJ p p TwoWays.choiJoint) : TiedGrid.St)).2 ∧
      TiedGrid.kf (TiedGrid.Fr.mk c false p true) = {TiedGrid.wayRec false c p true} ∧
      ∀ (c' : TiedGrid.Ctx) (p' : V3) (s' : Bool),
        TiedGrid.wayRec true c' p' s' ∉ TiedGrid.kf (TiedGrid.Fr.mk c false p true) := by
  have e0 : TwoWaysGrid.onlyAtJ p p TwoWays.choiJoint p p = TwoWays.choiJoint := if_pos ⟨rfl, rfl⟩
  have ez : ∀ p' q' : V3, p' ≠ p → TwoWaysGrid.onlyAtJ p p TwoWays.choiJoint p' q' = TwoWaysGrid.zeroJ :=
    fun p' q' h => if_neg (fun hh => h hh.1)
  have hc : cWith TwoWays.choiJoint ≠ ⟨0, 0, 0, 0⟩ ∧ cAgainst TwoWays.choiJoint ≠ ⟨0, 0, 0, 0⟩ :=
    ⟨fun h => absurd (congrArg Num4.r h) (by decide), fun h => absurd (congrArg Num4.r h) (by decide)⟩
  have hA : (TwoWays.choiJoint).1 ≠ ⟨0, 0, 0, 0⟩ := fun h => absurd (congrArg Num4.r h) one_ne_zero
  have hB : (TwoWays.choiJoint).2 ≠ ⟨0, 0, 0, 0⟩ := fun h => absurd (congrArg Num4.y h) one_ne_zero
  refine ⟨⟨level p, level p,
      ⟨fun p' q' hp' => ez p' q' (fun h => by rw [h] at hp'; exact lt_irrefl _ hp'), p, p, rfl,
        by rw [e0]; exact hc.1⟩,
      ⟨fun p' q' hp' => ez p' q' (fun h => by rw [h] at hp'; exact lt_irrefl _ hp'), p, p, rfl,
        by rw [e0]; exact hc.2⟩⟩,
    ⟨⟨p, p, by show (TwoWaysGrid.onlyAtJ p p TwoWays.choiJoint p p).1 ≠ ⟨0, 0, 0, 0⟩; rw [e0]; exact hA⟩,
      ⟨p, p, by show (TwoWaysGrid.onlyAtJ p p TwoWays.choiJoint p p).2 ≠ ⟨0, 0, 0, 0⟩; rw [e0]; exact hB⟩⟩,
    ⟨p, by
      show MarkWorld.SideOpen true (TwoWaysGrid.onlyAtJ p p TwoWays.choiJoint p p).1 ∨
        MarkWorld.SideOpen true (TwoWaysGrid.onlyAtJ p p TwoWays.choiJoint p p).2
      rw [e0]
      exact Or.inl (Or.inl one_ne_zero)⟩,
    ?_, rfl, ?_⟩
  · have em : ∀ p' q' : V3, (TiedGrid.made c false p true
        ((fun _ => false, TwoWaysGrid.onlyAtJ p p TwoWays.choiJoint) : TiedGrid.St)).2 p' q' =
        if q' = p then TwoWays.gainSecond true (TwoWaysGrid.onlyAtJ p p TwoWays.choiJoint p' p)
        else TwoWaysGrid.zeroJ := fun _ _ => rfl
    refine ⟨⟨p, ?_⟩, ?_, ?_⟩
    · show ((TiedGrid.made c false p true
        ((fun _ => false, TwoWaysGrid.onlyAtJ p p TwoWays.choiJoint) : TiedGrid.St)).2 p p).1 ≠
          ⟨0, 0, 0, 0⟩
      rw [em, if_pos rfl, e0]
      exact fun h => absurd (congrArg Num4.r h) one_ne_zero
    · rintro ⟨q', hq'⟩
      have hq2 : ((TiedGrid.made c false p true
        ((fun _ => false, TwoWaysGrid.onlyAtJ p p TwoWays.choiJoint) : TiedGrid.St)).2 p q').2 ≠
          ⟨0, 0, 0, 0⟩ := hq'
      rw [em] at hq2
      by_cases hq : q' = p
      · rw [if_pos hq, e0] at hq2
        exact hq2 rfl
      · rw [if_neg hq] at hq2
        exact hq2 rfl
    · rintro p' hp' t ⟨q', hq'⟩
      have hq2 : TwoWays.firstOpen t ((TiedGrid.made c false p true
        ((fun _ => false, TwoWaysGrid.onlyAtJ p p TwoWays.choiJoint) : TiedGrid.St)).2 p' q') := hq'
      rw [em] at hq2
      by_cases hq : q' = p
      · rw [if_pos hq, ez p' p hp'] at hq2
        cases t
        · exact hq2 rfl
        · exact hq2 rfl
      · rw [if_neg hq] at hq2
        cases t
        · exact hq2 rfl
        · exact hq2 rfl
  · intro c' p' s' h
    exact absurd (Finset.mem_singleton.mp h) (by simp [TiedGrid.wayRec, TwoWaysGrid.recAt])


/-- THE PAIR'S OWN SIDE. Take the two ways at one place with both sides of the mark of the pair open. A making
by the first way on one side and then one by the second on the other run, and leave the pair's side opposed
open at the place, its side alike shut there, and no side of it open anywhere else. The word keeps the two
ways' records and no record of the pair. -/
theorem two_makings_one_by_each_way_leave_the_pair_wholly_on_its_side_opposed (c : TiedGrid.Ctx)
    (p : V3) :
    TwoWaysGrid.openPairAt p true
        (TwoWaysGrid.onlyAtJ p p ((⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩) : TwoWays.Joint2)) ∧
      TwoWaysGrid.openPairAt p false
        (TwoWaysGrid.onlyAtJ p p ((⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩) : TwoWays.Joint2)) ∧
      Executes TiedGrid.step
        (Word.cons (TiedGrid.Fr.mk c true p true)
          (Word.cons (TiedGrid.Fr.mk c false p false) (Word.nil c)))
        ((fun _ => false, TwoWaysGrid.onlyAtJ p p ((⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩) : TwoWays.Joint2)) :
          TiedGrid.St)
        (TiedGrid.made c false p false (TiedGrid.made c true p true
          ((fun _ => false,
            TwoWaysGrid.onlyAtJ p p ((⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩) : TwoWays.Joint2)) : TiedGrid.St))) ∧
      TwoWaysGrid.openPairAt p false (TiedGrid.made c false p false (TiedGrid.made c true p true
          ((fun _ => false,
            TwoWaysGrid.onlyAtJ p p ((⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩) : TwoWays.Joint2)) : TiedGrid.St))).2 ∧
      ¬ TwoWaysGrid.openPairAt p true (TiedGrid.made c false p false (TiedGrid.made c true p true
          ((fun _ => false,
            TwoWaysGrid.onlyAtJ p p ((⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩) : TwoWays.Joint2)) : TiedGrid.St))).2 ∧
      (∀ p' : V3, p' ≠ p → ∀ u : Bool, ¬ TwoWaysGrid.openPairAt p' u
        (TiedGrid.made c false p false (TiedGrid.made c true p true
          ((fun _ => false,
            TwoWaysGrid.onlyAtJ p p ((⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩) : TwoWays.Joint2)) : TiedGrid.St))).2) ∧
      keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag c
        (Word.cons (TiedGrid.Fr.mk c true p true)
          (Word.cons (TiedGrid.Fr.mk c false p false) (Word.nil c))) =
        {TiedGrid.wayRec true c p true} ∪ {TiedGrid.wayRec false c p false} ∧
      ∀ (c' : TiedGrid.Ctx) (p' : V3) (u : Bool), TiedGrid.pairRec c' p' u ∉
        ({TiedGrid.wayRec true c p true} ∪ {TiedGrid.wayRec false c p false} : Finset TiedGrid.Rc) := by
  have e0 : TwoWaysGrid.onlyAtJ p p ((⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩) : TwoWays.Joint2) p p =
      (⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩) := if_pos ⟨rfl, rfl⟩
  have ed : ∀ p' : V3, (TiedGrid.made c false p false (TiedGrid.made c true p true
      ((fun _ => false,
        TwoWaysGrid.onlyAtJ p p ((⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩) : TwoWays.Joint2)) : TiedGrid.St))).2 p' p' =
      if p' = p then TwoWays.gainSecond false
        (if p' = p then TwoWays.gainFirst true
          (TwoWaysGrid.onlyAtJ p p ((⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩) : TwoWays.Joint2) p p)
        else TwoWaysGrid.zeroJ)
      else TwoWaysGrid.zeroJ := fun _ => rfl
  refine ⟨?_, ?_, ⟨_, ⟨⟨p, ?_⟩, rfl⟩, _, ⟨⟨p, ?_⟩, rfl⟩, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show TwoWaysGrid.gainPair true (TwoWaysGrid.onlyAtJ p p
      ((⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩) : TwoWays.Joint2) p p) ≠ TwoWaysGrid.zeroJ
    rw [e0]
    exact fun h => absurd (congrArg (fun J : TwoWays.Joint2 => J.1.r) h) one_ne_zero
  · show TwoWaysGrid.gainPair false (TwoWaysGrid.onlyAtJ p p
      ((⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩) : TwoWays.Joint2) p p) ≠ TwoWaysGrid.zeroJ
    rw [e0]
    exact fun h => absurd (congrArg (fun J : TwoWays.Joint2 => J.1.y) h) one_ne_zero
  · show (TwoWaysGrid.onlyAtJ p p ((⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩) : TwoWays.Joint2) p p).1 ≠ ⟨0, 0, 0, 0⟩
    rw [e0]
    exact fun h => absurd (congrArg Num4.r h) one_ne_zero
  · show MarkWorld.SideOpen false
        (if p = p then TwoWays.gainFirst true
          (TwoWaysGrid.onlyAtJ p p ((⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩) : TwoWays.Joint2) p p)
        else TwoWaysGrid.zeroJ).1 ∨
      MarkWorld.SideOpen false
        (if p = p then TwoWays.gainFirst true
          (TwoWaysGrid.onlyAtJ p p ((⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩) : TwoWays.Joint2) p p)
        else TwoWaysGrid.zeroJ).2
    rw [if_pos rfl, e0]
    exact Or.inl (Or.inl one_ne_zero)
  · show TwoWaysGrid.gainPair false _ ≠ TwoWaysGrid.zeroJ
    rw [ed, if_pos rfl, if_pos rfl, e0]
    exact fun h => absurd (congrArg (fun J : TwoWays.Joint2 => J.1.y) h) one_ne_zero
  · show ¬ TwoWaysGrid.gainPair true _ ≠ TwoWaysGrid.zeroJ
    rw [ed, if_pos rfl, if_pos rfl, e0]
    exact fun h => h rfl
  · intro p' hp' u
    show ¬ TwoWaysGrid.gainPair u _ ≠ TwoWaysGrid.zeroJ
    rw [ed, if_neg hp']
    cases u
    · exact fun h => h rfl
    · exact fun h => h rfl
  · show ({TiedGrid.wayRec true c p true} ∪ ({TiedGrid.wayRec false c p false} ∪ ∅) : Finset TiedGrid.Rc) = _
    rw [Finset.union_empty]
  · intro c' p' u h
    rcases Finset.mem_union.mp h with h | h
    · exact absurd (Finset.mem_singleton.mp h) (by simp [TiedGrid.wayRec, TiedGrid.pairRec])
    · exact absurd (Finset.mem_singleton.mp h) (by simp [TiedGrid.wayRec, TiedGrid.pairRec])

end APFSib.PairHingeThm

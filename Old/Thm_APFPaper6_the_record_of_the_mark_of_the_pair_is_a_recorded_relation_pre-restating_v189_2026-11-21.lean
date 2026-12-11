/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_the_record_of_the_mark_of_the_pair_is_a_recorded_relation
title: At one place and its two present marks, what can be found after makings is exactly what the records made allow, in the pull-back seat's record frame; so its theorems on a recorded relation hold of the record of the mark of the pair: the relation is fixed, each way is left without a side, and one way's side recorded as well fixes the other's
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The pull-back seat's Def_APFPaper1_RecordOccupant (allowed, HasSide, NoSide)
 and Thm_APFPaper1_RecordOccupant_sides (relation_recorded_members_free,
 relation_and_one_side_fix_the_other), its pass 22 of 2026-11-14, read on the build machine in its
 bundle v25, found with the same bytes in its bundle v54, and carried into this tree unchanged
 (sha256 37388b56568bcc90... and 939fe95a14162605...). This seat's Def_APFB02_EachTakesBothSides
 (EveryCombinationHeld, the finite-set form of B02's second sentence). Mismatch 14 of the world
 ledger, whose test this is.
status: PROVED of a SUPPLIED world, at one place, for the two marks then present, with no record of the
 rule between the makings. The pull-back seat's two theorems are imported and applied, not re-proved.
consumes_inputs: B02's second sentence, in the form EveryCombinationHeld, is a hypothesis of the two
 imported theorems. Here it is PROVED of the sides of the two ways' present marks
 (every_combination_of_the_two_ways_sides_is_held), not assumed. That form is this seat's encoding; its
 fidelity is not certified.
statement:
 - (the_two_ways_can_be_found_on_two_sides_iff, every_pair_of_sides_can_be_found_on_the_starting_pair)
   what the rest uses.
 - (after_a_making_what_can_be_found_is_what_its_record_allows,
   after_makings_what_can_be_found_is_what_their_records_allow,
   what_can_be_found_after_makings_is_what_the_records_made_allow) the bridge: from a joint on which
   every pair of sides can be found, the pairs of sides that can be found after any makings are the
   states the pull-back seat's frame calls allowed by the records made.
 - (over_the_two_sides_of_the_mark_of_the_pair_what_can_be_found_is_what_could_be) the two sides of
   the mark of the pair between them lose nothing.
 - (every_combination_of_the_two_ways_sides_is_held,
   every_combination_is_held_with_the_second_way_read_the_other_way_round) B02's second sentence, of
   these sides.
 - (the_record_of_the_side_alike_is_a_recorded_relation_that_leaves_each_way_without_a_side,
   the_record_of_the_side_opposed_is_a_recorded_relation_that_leaves_each_way_without_a_side,
   with_the_first_ways_side_recorded_as_well_the_second_has_the_same_side,
   with_the_first_ways_side_recorded_as_well_the_second_has_the_opposite_side) the pull-back seat's
   theorems, applied.
 - (having_no_side_in_the_record_frame_is_that_both_sides_can_be_found,
   having_a_side_in_the_record_frame_is_that_only_that_side_can_be_found) what "no side" and "a side"
   of that frame say in the world.
not claimed: anything across a record of the rule (after it the marks are other marks, and the record
 frame as carried in says nothing of them); that the frame's states are more than pairs of sides that
 can be found; that the record of the mark of the pair is the cost ledger's joint record; how often.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_TheTieAsAWord
import Definitions.Def_APFPaper1_RecordOccupant
import Definitions.Def_APFB02_EachTakesBothSides
import Theorems.Thm_APFPaper1_RecordOccupant_sides
import Theorems.Thm_APFPaper6_a_mark_of_the_pair_ties_two_ways_and_the_rule_carries_them_apart
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper1.RecordOccupant

namespace APFPaper6.TiedGrid

/-! ### What the rest uses -/

/-- The two ways can be found on a pair of sides exactly when that part of the joint is not nought. -/
theorem the_two_ways_can_be_found_on_two_sides_iff (J : TwoWays.Joint2) (t : Bool) :
    (canBe J (true, t) ↔ MarkWorld.SideOpen t J.1) ∧
      (canBe J (false, t) ↔ MarkWorld.SideOpen t J.2) := by
  constructor
  · constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact absurd h (TwoWays.no_side_is_open_where_nothing_is_held t)
    · intro h
      refine ⟨?_, Or.inl h⟩
      apply (TwoWays.something_is_held_iff_a_side_is_open J.1).mpr
      cases t
      · exact Or.inr h
      · exact Or.inl h
  · constructor
    · rintro ⟨_, h | h⟩
      · exact absurd h (TwoWays.no_side_is_open_where_nothing_is_held t)
      · exact h
    · intro h
      refine ⟨?_, Or.inr h⟩
      apply (TwoWays.something_is_held_iff_a_side_is_open J.2).mpr
      cases t
      · exact Or.inr h
      · exact Or.inl h

/-- On the pair the story starts from, every pair of sides can be found. -/
theorem every_pair_of_sides_can_be_found_on_the_starting_pair (x : Bool × Bool) :
    canBe (TwoWays.pairOf ⟨1, 0, 1, 0⟩ ⟨-1, 0, 1, 0⟩) x := by
  have k1 : ∀ (J : TwoWays.Joint2) (t : Bool), canBe J (true, t) ↔ MarkWorld.SideOpen t J.1 :=
    fun J t => (the_two_ways_can_be_found_on_two_sides_iff J t).1
  have k2 : ∀ (J : TwoWays.Joint2) (t : Bool), canBe J (false, t) ↔ MarkWorld.SideOpen t J.2 :=
    fun J t => (the_two_ways_can_be_found_on_two_sides_iff J t).2
  obtain ⟨a, b⟩ := x
  cases a <;> cases b <;>
    simp [k1, k2, TwoWays.pairOf, TwoWays.cmul, MarkWorld.SideOpen]

/-! ### The bridge -/

/-- After a making, the pairs of sides that can be found are those that could be found before and
that its record allows. -/
theorem after_a_making_what_can_be_found_is_what_its_record_allows (r : RecHere)
    (J : TwoWays.Joint2) (x : Bool × Bool) :
    canBe (gainRec r J) x ↔ canBe J x ∧ allowsHere r x := by
  have k1 : ∀ (J : TwoWays.Joint2) (t : Bool), canBe J (true, t) ↔ MarkWorld.SideOpen t J.1 :=
    fun J t => (the_two_ways_can_be_found_on_two_sides_iff J t).1
  have k2 : ∀ (J : TwoWays.Joint2) (t : Bool), canBe J (false, t) ↔ MarkWorld.SideOpen t J.2 :=
    fun J t => (the_two_ways_can_be_found_on_two_sides_iff J t).2
  obtain ⟨a, b⟩ := x
  rcases r with ⟨w, s⟩ | u
  · cases a <;> cases b <;> cases w <;> cases s <;>
      simp [k1, k2, gainRec, allowsHere, TwoWays.gainFirst, TwoWays.gainSecond, MarkWorld.SideOpen,
        MarkWorld.partOn]
  · cases a <;> cases b <;> cases u <;>
      simp [k1, k2, gainRec, allowsHere, TwoWaysGrid.gainPair, MarkWorld.SideOpen]

/-- After any makings, one after another, the pairs of sides that can be found are those that could
be found before and that every record made allows. -/
theorem after_makings_what_can_be_found_is_what_their_records_allow (L : List RecHere)
    (J : TwoWays.Joint2) (x : Bool × Bool) :
    canBe (L.foldr gainRec J) x ↔ canBe J x ∧ ∀ r ∈ L, allowsHere r x := by
  induction L with
  | nil => simp
  | cons r L ih =>
      rw [List.foldr_cons, after_a_making_what_can_be_found_is_what_its_record_allows, ih,
        List.forall_mem_cons]
      tauto

/-- The bridge to the pull-back seat's record frame. From a joint on which every pair of sides can be
found, the pairs of sides that can be found after any makings are exactly the states that frame calls
allowed by the records made. -/
theorem what_can_be_found_after_makings_is_what_the_records_made_allow (J : TwoWays.Joint2)
    (hfull : ∀ x, canBe J x) (L : List RecHere) (x : Bool × Bool) :
    canBe (L.foldr gainRec J) x ↔ x ∈ allowed allowsHere L.toFinset := by
  rw [after_makings_what_can_be_found_is_what_their_records_allow]
  constructor
  · rintro ⟨_, h⟩ r hr
    exact h r (List.mem_toFinset.mp hr)
  · intro h
    exact ⟨hfull x, fun r hr => h r (List.mem_toFinset.mpr hr)⟩

/-- Over its two sides, a making of the mark of the pair loses nothing: a pair of sides can be found
exactly when it can be found after one of the two gains. -/
theorem over_the_two_sides_of_the_mark_of_the_pair_what_can_be_found_is_what_could_be
    (J : TwoWays.Joint2) (x : Bool × Bool) :
    canBe J x ↔ ∃ u : Bool, canBe (TwoWaysGrid.gainPair u J) x := by
  constructor
  · intro h
    obtain ⟨a, b⟩ := x
    cases a <;> cases b
    · exact ⟨true, (after_a_making_what_can_be_found_is_what_its_record_allows (Sum.inr true) J
        (false, false)).mpr ⟨h, rfl⟩⟩
    · exact ⟨false, (after_a_making_what_can_be_found_is_what_its_record_allows (Sum.inr false) J
        (false, true)).mpr ⟨h, rfl⟩⟩
    · exact ⟨false, (after_a_making_what_can_be_found_is_what_its_record_allows (Sum.inr false) J
        (true, false)).mpr ⟨h, rfl⟩⟩
    · exact ⟨true, (after_a_making_what_can_be_found_is_what_its_record_allows (Sum.inr true) J
        (true, true)).mpr ⟨h, rfl⟩⟩
  · rintro ⟨u, h⟩
    exact ((after_a_making_what_can_be_found_is_what_its_record_allows (Sum.inr u) J x).mp h).1

/-! ### B02's second sentence, of the sides of the two ways' present marks -/

theorem every_combination_of_the_two_ways_sides_is_held :
    APFB02.EveryCombinationHeld readsWay := by
  intro _ v
  refine ⟨(v true, v false), fun e _ => ?_⟩
  cases e <;> rfl

theorem every_combination_is_held_with_the_second_way_read_the_other_way_round :
    APFB02.EveryCombinationHeld readsWayOpposed := by
  intro _ v
  refine ⟨(v true, !v false), fun e _ => ?_⟩
  cases e
  · show (!(!v false)) = v false
    exact Bool.not_not _
  · rfl

/-! ### The pull-back seat's theorems, applied -/

/-- The record of the side "alike" alone: some pair of sides is allowed, every allowed pair has the
two ways alike, and neither way has a side. The pull-back seat's `relation_recorded_members_free`,
applied. -/
theorem the_record_of_the_side_alike_is_a_recorded_relation_that_leaves_each_way_without_a_side :
    (allowed allowsHere ({Sum.inr true} : Finset RecHere)).Nonempty ∧
      (∀ x ∈ allowed allowsHere ({Sum.inr true} : Finset RecHere),
        readsWay true x = readsWay false x) ∧
      NoSide readsWay allowsHere ({Sum.inr true} : Finset RecHere) true ∧
      NoSide readsWay allowsHere ({Sum.inr true} : Finset RecHere) false :=
  relation_recorded_members_free readsWay allowsHere
    every_combination_of_the_two_ways_sides_is_held true false (Sum.inr true) (fun _ => Iff.rfl)

/-- The record of the side "opposed" alone, with the second way's sides read the other way round: the
relation is fixed, and neither way has a side. -/
theorem the_record_of_the_side_opposed_is_a_recorded_relation_that_leaves_each_way_without_a_side :
    (allowed allowsHere ({Sum.inr false} : Finset RecHere)).Nonempty ∧
      (∀ x ∈ allowed allowsHere ({Sum.inr false} : Finset RecHere),
        readsWayOpposed true x = readsWayOpposed false x) ∧
      NoSide readsWayOpposed allowsHere ({Sum.inr false} : Finset RecHere) true ∧
      NoSide readsWayOpposed allowsHere ({Sum.inr false} : Finset RecHere) false :=
  relation_recorded_members_free readsWayOpposed allowsHere
    every_combination_is_held_with_the_second_way_read_the_other_way_round true false
    (Sum.inr false) (fun _ => Iff.rfl)

/-- With the record of the first way's side kept as well as the record of "alike", the second way has
the same side. The pull-back seat's `relation_and_one_side_fix_the_other`, applied. -/
theorem with_the_first_ways_side_recorded_as_well_the_second_has_the_same_side (b : Bool) :
    HasSide readsWay allowsHere ({Sum.inr true, Sum.inl (true, b)} : Finset RecHere) false b :=
  relation_and_one_side_fix_the_other readsWay allowsHere
    every_combination_of_the_two_ways_sides_is_held true false (Sum.inr true) (Sum.inl (true, b)) b
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)

/-- With the record of the first way's side kept as well as the record of "opposed", the second way,
read the other way round, has that side: it has the opposite side. -/
theorem with_the_first_ways_side_recorded_as_well_the_second_has_the_opposite_side (b : Bool) :
    HasSide readsWayOpposed allowsHere ({Sum.inr false, Sum.inl (true, b)} : Finset RecHere) false
      b :=
  relation_and_one_side_fix_the_other readsWayOpposed allowsHere
    every_combination_is_held_with_the_second_way_read_the_other_way_round true false
    (Sum.inr false) (Sum.inl (true, b)) b (fun _ => Iff.rfl) (fun _ => Iff.rfl)

/-! ### What "no side" and "a side" of that frame say in the world -/

/-- In the record frame a way has no side exactly when, in the world, it can be found on either side
after the makings. -/
theorem having_no_side_in_the_record_frame_is_that_both_sides_can_be_found (J : TwoWays.Joint2)
    (hfull : ∀ x, canBe J x) (L : List RecHere) (w : Bool) :
    NoSide readsWay allowsHere L.toFinset w ↔
      (∃ x, canBe (L.foldr gainRec J) x ∧ readsWay w x = true) ∧
        (∃ y, canBe (L.foldr gainRec J) y ∧ readsWay w y = false) := by
  have key := what_can_be_found_after_makings_is_what_the_records_made_allow J hfull L
  constructor
  · rintro ⟨⟨x, hx, e⟩, ⟨y, hy, e'⟩⟩
    exact ⟨⟨x, (key x).mpr hx, e⟩, ⟨y, (key y).mpr hy, e'⟩⟩
  · rintro ⟨⟨x, hx, e⟩, ⟨y, hy, e'⟩⟩
    exact ⟨⟨x, (key x).mp hx, e⟩, ⟨y, (key y).mp hy, e'⟩⟩

/-- In the record frame a way has a side exactly when, in the world, something can be found after the
makings and that way can be found on that side only. -/
theorem having_a_side_in_the_record_frame_is_that_only_that_side_can_be_found
    (J : TwoWays.Joint2) (hfull : ∀ x, canBe J x) (L : List RecHere) (w b : Bool) :
    HasSide readsWay allowsHere L.toFinset w b ↔
      (∃ x, canBe (L.foldr gainRec J) x) ∧
        ∀ x, canBe (L.foldr gainRec J) x → readsWay w x = b := by
  have key := what_can_be_found_after_makings_is_what_the_records_made_allow J hfull L
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    exact ⟨⟨x, (key x).mpr hx⟩, fun y hy => h y ((key y).mp hy)⟩
  · rintro ⟨⟨x, hx⟩, h⟩
    exact ⟨⟨x, (key x).mp hx⟩, fun y hy => h y ((key y).mpr hy)⟩

end APFPaper6.TiedGrid

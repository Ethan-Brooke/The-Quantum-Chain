/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFOne_on_the_chains_field_end_the_occupants_knock_turns_its_point_alone_knocks_at_two_points_commute_together_they_are_the_common_knock_which_goes_with_every_move_one_alone_does_not
title: On the chain's field end, with every ring held: the occupant's knock at its point turns that point's number by
 the unit and no other; knocks at two points commute, and four at one point come back; the knocks at the points of a
 list are the common knock there; the common knock goes with every move of the grid, and a knock at one point that
 holds a number does not, so no map that goes with every move is such a knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-07 22:08 Pacific: "Yes, need to get this on the tree",
 to this seat's plan of 22:06, step 1: K4's commuting, unital and shared-turn clauses on the chain's field end. A
 direction; not a ruling. On file and used: the end E5 and its file's statements 1 and 3 (a held ring knocked is
 held, and the tally of a family of held rings all knocked is its tally knocked); Sib's file of the field of
 families, statement 4 (the number of a knocked tally is the turn in place by the unit of its number); record 122,
 the author's ruling of 6 December 09:20 Pacific that a hold is the occupant's own step of re-entry, by which the
 knock at a point is the occupant's own step there. Sib's MSG 230 (R2Derive) and MSG 231 (R2Occupant): her
 argument, that the world's common steps treat every place alike and a knock at one place does not, is restated
 here on the chain's own field of families in place of the bridge's steps. Paper 5's K4 (Supplement v7.33):
 composites' embeddings commuting, unital and orientation-synchronized; these statements are of that shape at the
 field end, by this seat's reading.
status: PROVED, of the definitions on file. SUPPLIED: the field of families as the end E5 types it, with its points
 the whole points of the grid; the knock at one point and the move along the grid, defined beside this file. The
 rings held enter as a hypothesis, as at E5.
statement: in words. A field of families has at each point of the grid a list of contexts of two of
 Spencer-Brown's rings; its number at a point is the number of the tally there. "Every ring held" is said of every
 ring of every context at every point.
 1. Knocking the contexts at one point keeps every ring held.
 2. With every ring held, knocking the contexts at the point q turns the number at q by the unit, in place, and
    leaves the number at every other point.
 3. Knocks at any two points commute: the field is the same whichever is done first.
 4. With every ring held, four knocks at one point leave every number as it was.
 5. The common knock, at each point, is that point's own knock there.
 6. On a list of distinct points, the knocks at each point in turn are the common knock at the points of the
    list, and leave every other point.
 7. The common knock goes with every move of the grid, and moves of the grid go with one another; going with every
    move is kept when two maps are done one after the other.
 8. With every ring held, a knock at a point whose number is not nought does not go with any move of the grid
    other than by nought: moved then knocked differs from knocked then moved.
 9. So a map of fields of families that goes with every move of the grid is not the knock at a point q, wherever
    some field with every ring held has a number at q that is not nought.
note: What it shows, by this seat's reading of K4's words. The occupant's own step (record 122) at one point is a
 turn by the unit there alone (statement 2), the local turns commute (3), each comes back in four (4), and together
 they are the one common turn (5, 6): the field end's turn is one shared quarter turn, made of the points' own. The
 common turn treats every point alike and the occupant's own does not (7 to 9): this is Sib's R2Derive on the
 chain's objects, with no bridge, no link and no tick. WHAT IT DOES NOT SHOW. That K4 is discharged, or any of its
 clauses as Paper 5 words them: no composite of two parts and no algebra is typed here. That a field with a number
 that is not nought at a point exists among the worlds on file; statements 8 and 9 take it as given. That the
 occupant's knock is admitted, or at what price. Anything about the complex unit in what can be read: that is Sib's
 bridge result, beside the chain. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheKnockOfTheFamiliesAtOnePointAtEveryPointAndOnAListOfPointsAndAFieldOfFamiliesMovedAlongTheGrid
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring

set_option autoImplicit false

namespace APFOne.OnePointKnock

open APFOne.FamilyOnTheRing APFOne.TheFamilyOnTheRing
open APFPaper5.K1.SideAndRing (held knock)
open APFPaper6.TurnRule3 (V3 Num4 turnInPlace qmul)

theorem the_turn_by_the_unit (v : Num4) : turnInPlace ⟨0, 1, 0, 0⟩ v = ⟨-v.x, v.r, -v.z, v.y⟩ := by
  ext <;> simp [turnInPlace, qmul]

theorem the_turn_by_the_unit_leaves_only_nought (v : Num4) (h : turnInPlace ⟨0, 1, 0, 0⟩ v = v) :
    v = ⟨0, 0, 0, 0⟩ := by
  rw [the_turn_by_the_unit] at h
  have h1 := congrArg Num4.r h
  have h2 := congrArg Num4.x h
  have h3 := congrArg Num4.y h
  have h4 := congrArg Num4.z h
  simp only at h1 h2 h3 h4
  ext <;> simp <;> omega

/-- **1. Knocking the contexts at one point keeps every ring held.** -/
theorem knocking_one_point_keeps_every_ring_held (q : V3) (FF : FamilyField)
    (hs : ∀ p, ∀ c ∈ FF p, held c.1 ∧ held c.2) :
    ∀ p, ∀ c ∈ knockAtPoint q FF p, held c.1 ∧ held c.2 := by
  intro p c hc
  unfold knockAtPoint at hc
  split_ifs at hc with h
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    exact ⟨(a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ (hs p c0 hc0).1).1,
      (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ (hs p c0 hc0).2).1⟩
  · exact hs p c hc

theorem the_point_test_is_equality (p q : V3) : (p.x = q.x ∧ p.y = q.y ∧ p.z = q.z) ↔ p = q := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact V3.ext h1 h2 h3
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩

/-- **2. With every ring held, the knock at the point `q` turns the number there by the unit.** -/
theorem with_every_ring_held_the_knock_at_one_point_turns_the_number_there_by_the_unit
    (q : V3) (FF : FamilyField) (hs : ∀ p, ∀ c ∈ FF p, held c.1 ∧ held c.2) :
    numField (knockAtPoint q FF) q = turnInPlace ⟨0, 1, 0, 0⟩ (numField FF q) := by
  unfold numField knockAtPoint
  rw [if_pos ⟨rfl, rfl, rfl⟩]
  show APFSib.UnitWays.numT (tallyOf ((FF q).map fun c => (knock c.1, knock c.2))) = _
  rw [the_tally_of_a_family_of_held_rings_all_knocked_is_its_tally_knocked (FF q) (hs q),
    APFSib.AFieldOfFamilies.the_number_of_a_knocked_tally_is_the_turn_in_place_by_the_unit_of_its_number]

/-- **2. And it leaves the number at every other point, held or not.** -/
theorem the_knock_at_one_point_leaves_the_number_at_every_other_point
    (q : V3) (FF : FamilyField) (p : V3) (hp : p ≠ q) :
    numField (knockAtPoint q FF) p = numField FF p := by
  unfold numField knockAtPoint
  rw [if_neg (fun h => hp ((the_point_test_is_equality p q).1 h))]

/-- **3. Knocks at any two points commute.** -/
theorem knocks_at_any_two_points_commute (q q' : V3) (FF : FamilyField) :
    knockAtPoint q (knockAtPoint q' FF) = knockAtPoint q' (knockAtPoint q FF) := by
  funext p
  simp only [knockAtPoint]
  split_ifs <;> rfl

/-- **4. With every ring held, four knocks at one point leave every number as it was.** -/
theorem with_every_ring_held_four_knocks_at_one_point_leave_every_number (q : V3) (FF : FamilyField)
    (hs : ∀ p, ∀ c ∈ FF p, held c.1 ∧ held c.2) :
    numField (knockAtPoint q (knockAtPoint q (knockAtPoint q (knockAtPoint q FF)))) = numField FF := by
  have h1 := knocking_one_point_keeps_every_ring_held q FF hs
  have h2 := knocking_one_point_keeps_every_ring_held q _ h1
  have h3 := knocking_one_point_keeps_every_ring_held q _ h2
  funext p
  rcases Classical.em (p = q) with hp | hp
  · subst hp
    rw [with_every_ring_held_the_knock_at_one_point_turns_the_number_there_by_the_unit p _ h3,
      with_every_ring_held_the_knock_at_one_point_turns_the_number_there_by_the_unit p _ h2,
      with_every_ring_held_the_knock_at_one_point_turns_the_number_there_by_the_unit p _ h1,
      with_every_ring_held_the_knock_at_one_point_turns_the_number_there_by_the_unit p _ hs]
    simp only [the_turn_by_the_unit, neg_neg]
  · rw [the_knock_at_one_point_leaves_the_number_at_every_other_point q _ p hp,
      the_knock_at_one_point_leaves_the_number_at_every_other_point q _ p hp,
      the_knock_at_one_point_leaves_the_number_at_every_other_point q _ p hp,
      the_knock_at_one_point_leaves_the_number_at_every_other_point q _ p hp]

/-- **5. The common knock, at each point, is that point's own knock there.** -/
theorem the_common_knock_at_each_point_is_that_points_own_knock_there (FF : FamilyField) (p : V3) :
    knockEveryPoint FF p = knockAtPoint p FF p := by
  unfold knockEveryPoint knockAtPoint
  rw [if_pos ⟨rfl, rfl, rfl⟩]

/-- **6. On a list of distinct points, the knocks at each point are the common knock at the points of the list.** -/
theorem on_a_list_of_distinct_points_the_knocks_at_each_are_the_common_knock_there (L : List V3) (hL : L.Nodup)
    (FF : FamilyField) (p : V3) (hp : p ∈ L) :
    knockOnList L FF p = (FF p).map knockCtx := by
  induction L with
  | nil => simp at hp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    have e : knockOnList (a :: L) FF = knockAtPoint a (knockOnList L FF) := rfl
    rw [e]
    unfold knockAtPoint
    rcases Classical.em (p = a) with ha | ha
    · subst ha
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      have hrest : ∀ L' : List V3, p ∉ L' → knockOnList L' FF p = FF p := by
        intro L' hn
        induction L' with
        | nil => rfl
        | cons b L' ih' =>
          have e' : knockOnList (b :: L') FF = knockAtPoint b (knockOnList L' FF) := rfl
          rw [e']
          unfold knockAtPoint
          have hb : p ≠ b := fun h => hn (h ▸ List.mem_cons_self ..)
          rw [if_neg (fun h => hb ((the_point_test_is_equality p b).1 h))]
          exact ih' (fun h => hn (List.mem_cons_of_mem _ h))
      rw [hrest L hL.1]
    · rw [if_neg (fun h => ha ((the_point_test_is_equality p a).1 h))]
      exact ih hL.2 ((List.mem_cons.1 hp).resolve_left ha)

/-- **6. And they leave every point off the list.** -/
theorem the_knocks_on_a_list_leave_every_point_off_it (L : List V3) (FF : FamilyField) (p : V3) (hp : p ∉ L) :
    knockOnList L FF p = FF p := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have e : knockOnList (b :: L) FF = knockAtPoint b (knockOnList L FF) := rfl
    rw [e]
    unfold knockAtPoint
    have hb : p ≠ b := fun h => hp (h ▸ List.mem_cons_self ..)
    rw [if_neg (fun h => hb ((the_point_test_is_equality p b).1 h))]
    exact ih (fun h => hp (List.mem_cons_of_mem _ h))

/-- **7. The common knock goes with every move of the grid; moves go with one another; and going with every move
is kept when two maps are done one after the other.** -/
theorem the_common_knock_goes_with_every_move_of_the_grid (d : V3) (FF : FamilyField) :
    knockEveryPoint (moveBy d FF) = moveBy d (knockEveryPoint FF) := rfl

theorem moves_of_the_grid_go_with_one_another (d e : V3) (FF : FamilyField) :
    moveBy d (moveBy e FF) = moveBy e (moveBy d FF) := by
  funext p
  show FF _ = FF _
  congr 1
  ext <;> simp <;> ring

theorem going_with_every_move_is_kept_when_two_maps_are_done_one_after_the_other
    (S T : FamilyField → FamilyField) (hS : ∀ d FF, S (moveBy d FF) = moveBy d (S FF))
    (hT : ∀ d FF, T (moveBy d FF) = moveBy d (T FF)) :
    ∀ d FF, S (T (moveBy d FF)) = moveBy d (S (T FF)) := by
  intro d FF
  rw [hT, hS]

/-- **8. With every ring held, a knock at a point whose number is not nought does not go with a move of the grid
other than by nought.** -/
theorem with_every_ring_held_a_knock_at_a_point_holding_a_number_does_not_go_with_a_move_of_the_grid
    (q d : V3) (hd : d ≠ ⟨0, 0, 0⟩) (FF : FamilyField) (hs : ∀ p, ∀ c ∈ FF p, held c.1 ∧ held c.2)
    (hq : numField FF q ≠ ⟨0, 0, 0, 0⟩) :
    numField (knockAtPoint q (moveBy d FF)) ≠ numField (moveBy d (knockAtPoint q FF)) := by
  intro h
  have e := congrFun h ⟨q.x + d.x, q.y + d.y, q.z + d.z⟩
  have hne : (⟨q.x + d.x, q.y + d.y, q.z + d.z⟩ : V3) ≠ q := by
    intro he
    apply hd
    have h1 := congrArg V3.x he
    have h2 := congrArg V3.y he
    have h3 := congrArg V3.z he
    simp only at h1 h2 h3
    ext <;> simp <;> omega
  have hback : (⟨q.x + d.x - d.x, q.y + d.y - d.y, q.z + d.z - d.z⟩ : V3) = q := by
    ext <;> simp
  have lhs : numField (knockAtPoint q (moveBy d FF)) ⟨q.x + d.x, q.y + d.y, q.z + d.z⟩ = numField FF q := by
    rw [the_knock_at_one_point_leaves_the_number_at_every_other_point q _ _ hne]
    simp only [numField, moveBy, hback]
  have rhs : numField (moveBy d (knockAtPoint q FF)) ⟨q.x + d.x, q.y + d.y, q.z + d.z⟩ =
      turnInPlace ⟨0, 1, 0, 0⟩ (numField FF q) := by
    rw [← with_every_ring_held_the_knock_at_one_point_turns_the_number_there_by_the_unit q FF hs]
    simp only [numField, moveBy, hback]
  rw [lhs, rhs] at e
  exact hq (the_turn_by_the_unit_leaves_only_nought _ e.symm)

/-- **9. So a map that goes with every move of the grid is not the knock at a point `q`, wherever some field with
every ring held has a number at `q` that is not nought.** -/
theorem a_map_that_goes_with_every_move_of_the_grid_is_no_knock_at_one_point
    (S : FamilyField → FamilyField) (hS : ∀ d FF, S (moveBy d FF) = moveBy d (S FF))
    (q : V3) (FF : FamilyField) (hs : ∀ p, ∀ c ∈ FF p, held c.1 ∧ held c.2)
    (hq : numField FF q ≠ ⟨0, 0, 0, 0⟩) :
    S ≠ knockAtPoint q := by
  intro h
  rw [h] at hS
  exact with_every_ring_held_a_knock_at_a_point_holding_a_number_does_not_go_with_a_move_of_the_grid
    q ⟨1, 0, 0⟩ (by intro e; have := congrArg V3.x e; simp at this) FF hs hq
    (congrArg numField (hS ⟨1, 0, 0⟩ FF))

end APFOne.OnePointKnock

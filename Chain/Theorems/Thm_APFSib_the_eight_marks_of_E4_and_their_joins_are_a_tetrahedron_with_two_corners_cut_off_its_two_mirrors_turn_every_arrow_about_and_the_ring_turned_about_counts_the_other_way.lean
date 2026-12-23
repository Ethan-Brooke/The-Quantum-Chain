/-
name: APFSib_the_eight_marks_of_E4_and_their_joins_are_a_tetrahedron_with_two_corners_cut_off_its_two_mirrors_turn_every_arrow_about_and_the_ring_turned_about_counts_the_other_way
title: The eight marks of E4 and their joins are a tetrahedron with two corners cut off; its two mirrors turn every arrow about, and the ring turned about counts the other way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, 21 December 2026, 21:28 Pacific (MSG Sib 655); research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Join two marks of E4 when one reads the other. The marks and joins are the corners and edges of a tetrahedron with two corners
    cut off: three at every mark, in one piece with any two marks out, six faces, every join on two of them.
 2. Four renamings keep the solid: none, the half turn, and two mirrors. The first two keep the wiring.
 3. The half turn is two knocks, and none of the four is one knock.
 4. Each mirror turns every arrow about. With the arrows turned about and the knock read at 1 and 5, it is the same ring renamed;
    the same four patterns are its rests, and a knock takes it round them the other way.
 5. It can be drawn in space with whole coordinates. Where the mirror through 2 and 3 is a mirror of space, the two output edges
    are at right angles.
 6. The ring of six is not such a ring: it has no half turn.
note: With the labels kept, each rest of the ring turned about is held by the opposite input (Auditor 270). Reversing the arrows between marks does not reverse the wire from outside. Not said: why every occupant's arrows run the same way (record 200), or anything of two occupants (P10). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSolidOfTheRingOfEightItsCornersEdgesFacesMirrorsAndTheRingTurnedAbout

set_option autoImplicit false

namespace APFSib.Solid

open LawsOfForm

/-- `reads` and `takesKnock` are the wiring of `eightStep`: a mark is drawn exactly when nothing it reads is. -/
theorem the_wiring_is_eightStep (a : Bool) (s : Fin 8 → Bool) (i : Fin 8) :
    eightStep a s i = !((takesKnock i && a) || (reads i).any s) := by
  fin_cases i <;> simp [eightStep, nor2, reads, takesKnock]

/-- The eight marks are the corners of a tetrahedron with two corners cut off, each once, and two marks are joined
exactly when their corners share an edge. -/
theorem the_ring_is_a_tetrahedron_with_two_corners_cut :
    Function.Injective corner ∧ (∀ v, IsCorner v ↔ ∃ i, corner i = v) ∧
      ∀ i j, joined i j = true ↔ IsEdge (corner i) (corner j) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Every mark is joined to three others, and there are twelve joins. -/
theorem three_at_every_mark :
    (∀ i, (Finset.univ.filter fun j => joined i j).card = 3) ∧
      (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2 ∧ joined p.1 p.2).card = 12 := by
  decide +kernel

/-- Take any two marks out, and the rest is still in one piece: every mark left is reached from every other. -/
theorem in_one_piece_with_any_two_out (a b i : Fin 8) (ha : i ≠ a) (hb : i ≠ b) :
    ((spread a b)^[5]) {i} = Finset.univ.filter fun j => j ≠ a ∧ j ≠ b := by
  revert a b i; decide +kernel

/-- Every side is a join, and every join is a side of exactly two faces. -/
theorem every_join_is_on_two_faces :
    (∀ f ∈ faces, ∀ p ∈ sides f, joined p.1 p.2 = true) ∧
      ∀ i j, joined i j = true → (faces.filter (onFace i j)).length = 2 := by
  decide +kernel

/-- The five-sided and four-sided faces are loops. The two cuts are not, and each cut holds one mark that reads the
knock. -/
theorem which_faces_are_loops :
    faces.map isLoop = [false, false, true, true, true, true] ∧
      faces.map (fun f => (f.filter takesKnock).length) = [1, 1, 1, 1, 1, 1] := by
  decide +kernel

/-- Five marks in a loop, each the opposite of the last: no way of drawing them agrees with itself. -/
theorem five_deny_themselves : ¬ ∃ s : Fin 5 → Bool, ∀ i, s (i + 1) = !(s i) := by decide +kernel

/-- Four in a loop, each the opposite of the last: there are two ways, one the reverse of the other. -/
theorem four_can_hold (s : Fin 4 → Bool) :
    (∀ i, s (i + 1) = !(s i)) ↔ s = ![true, false, true, false] ∨ s = ![false, true, false, true] := by
  revert s; decide +kernel

/-- Exactly two joins run both ways, 2 with 3 and 6 with 7. They are two opposite edges of the tetrahedron: the one
between the two cuts, and the one between the two corners left. -/
theorem the_two_that_run_both_ways :
    (∀ i j, i < j → ((j ∈ reads i ∧ i ∈ reads j) ↔ (i = 2 ∧ j = 3) ∨ (i = 6 ∧ j = 7))) ∧
      corner 2 = endAt 0 1 ∧ corner 3 = endAt 1 0 ∧ corner 6 = endAt 2 3 ∧ corner 7 = endAt 3 2 := by
  decide +kernel

/-- No renaming is missed. -/
theorem grow_has_all {n : Nat} (J : Fin n → Fin n → Bool) (p : Fin n → Fin n) (hi : Function.Injective p)
    (hj : ∀ i j, J (p i) (p j) = J i j) :
    ∀ is : List (Fin n), is.Nodup → (is.map fun i => (i, p i)) ∈ grow J is
  | [], _ => by simp [grow]
  | i :: is, h => by
      have h' := List.nodup_cons.1 h
      simp only [grow, List.map_cons, List.mem_flatMap, List.mem_map, List.mem_filter]
      refine ⟨_, grow_has_all J p hi hj is h'.2, p i, ⟨List.mem_finRange _, ?_⟩, rfl⟩
      simp only [fits, List.all_eq_true, List.mem_map]
      rintro q ⟨k, hk, rfl⟩
      have : p i ≠ p k := fun e => h'.1 (hi e ▸ hk)
      simp [hj, this]

/-- The solid has four renamings and no more: none, the half turn, and two mirrors. -/
theorem four_turn_the_solid (p : Fin 8 → Fin 8) :
    KeepsTheSolid p ↔ p = id ∨ p = half ∨ p = mirrorA ∨ p = mirrorB := by
  constructor
  · rintro ⟨hi, hj⟩
    have h := grow_has_all joined p hi hj (List.finRange 8) (List.nodup_finRange 8)
    have key : ∀ l ∈ grow joined (List.finRange 8), l = (List.finRange 8).map (fun i => (i, id i)) ∨
        l = (List.finRange 8).map (fun i => (i, half i)) ∨ l = (List.finRange 8).map (fun i => (i, mirrorA i)) ∨
        l = (List.finRange 8).map (fun i => (i, mirrorB i)) := by decide +kernel
    have back : ∀ q : Fin 8 → Fin 8, (List.finRange 8).map (fun i => (i, p i)) = (List.finRange 8).map
        (fun i => (i, q i)) → p = q := fun q e => by
      funext i; have := List.map_inj_left.1 e i (List.mem_finRange i); simpa using this
    rcases key _ h with h | h | h | h
    · exact Or.inl (back _ h)
    · exact Or.inr (Or.inl (back _ h))
    · exact Or.inr (Or.inr (Or.inl (back _ h)))
    · exact Or.inr (Or.inr (Or.inr (back _ h)))
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-- Of the four, two keep the wiring: none, and the half turn. -/
theorem two_keep_the_wiring (p : Fin 8 → Fin 8) : KeepsTheWiring p ↔ p = id ∨ p = half := by
  constructor
  · rintro ⟨hi, hw⟩
    have hs : KeepsTheSolid p := ⟨hi, fun i j => by simp only [joined, hw]⟩
    rcases (four_turn_the_solid p).1 hs with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · subst h; exact absurd (hw 1 0) (by decide +kernel)
    · subst h; exact absurd (hw 1 0) (by decide +kernel)
  · rintro (rfl | rfl) <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-- **The two mirrors turn every arrow about.** `j` reads `i` in the ring exactly when, in the mirror, `i` reads `j`. -/
theorem the_mirrors_turn_every_arrow (i j : Fin 8) :
    (j ∈ reads i ↔ mirrorA i ∈ reads (mirrorA j)) ∧ (j ∈ reads i ↔ mirrorB i ∈ reads (mirrorB j)) := by
  revert i j; decide +kernel

/-- These are all the ways the ring can hold still. -/
theorem the_rests (a : Bool) (s : Fin 8 → Bool) :
    eightStep a s = s ↔ ∃ k, input k = a ∧ rest k = s := by
  constructor
  · intro h
    have e : s = ![s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7] := by funext i; fin_cases i <;> rfl
    have key : ∀ a b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
        eightStep a ![b0, b1, b2, b3, b4, b5, b6, b7] = ![b0, b1, b2, b3, b4, b5, b6, b7] →
        ∃ k, input k = a ∧ rest k = ![b0, b1, b2, b3, b4, b5, b6, b7] := by decide +kernel
    rw [e] at h ⊢; exact key _ _ _ _ _ _ _ _ _ h
  · rintro ⟨k, rfl, rfl⟩; revert k; decide +kernel

theorem settle_stays (a : Bool) (s : Fin 8 → Bool) (h : eightStep a s = s) (n : Nat) :
    settle eightStep a n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [settle, ih, h]

/-- Change the knock's mark over, and the ring goes on to the next rest, and stays. -/
theorem a_knock_goes_on_by_one (k : Fin 4) :
    settle eightStep (input (k + 1)) 5 (rest k) = rest (k + 1) ∧
      eightStep (input (k + 1)) (rest (k + 1)) = rest (k + 1) := by
  revert k; decide +kernel

/-- The half turn of the solid takes every rest two on: it does what two knocks do. -/
theorem the_half_turn_is_two_knocks (k : Fin 4) : (fun i => rest k (half i)) = rest (k + 2) := by
  revert k; decide +kernel

/-- No renaming of the solid does what one knock does, or what one knock back does. -/
theorem no_turn_of_the_solid_is_one_knock (p : Fin 8 → Fin 8) (hp : KeepsTheSolid p) :
    ¬ (∀ k, (fun i => rest k (p i)) = rest (k + 1)) ∧ ¬ (∀ k, (fun i => rest k (p i)) = rest (k + 3)) := by
  rcases (four_turn_the_solid p).1 hp with rfl | rfl | rfl | rfl <;> decide +kernel

/-- One knock is a quarter turn of the number. -/
theorem a_knock_is_the_quarter_turn (k : Fin 4) : number (rest (k + 1)) = ⟨0, 1⟩ * number (rest k) := by
  revert k; decide +kernel

/-- For any state, at rest or not: the half turn is the reverse, one mirror turns the number over (`i` to `−i`), and
the other does so and reverses it. -/
theorem what_each_does_to_the_number (s : Fin 8 → Bool) :
    number (fun i => s (half i)) = -number s ∧ number (fun i => s (mirrorA i)) = star (number s) ∧
      number (fun i => s (mirrorB i)) = -star (number s) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [number, sign, half, mirrorA, mirrorB]

/-- 1 and 5 are the marks that only one other reads. With the arrows turned about, they are the ones with a place left
for the knock. -/
theorem where_the_knock_goes (i : Fin 8) : (readBy i).length = if i = 1 ∨ i = 5 then 1 else 2 := by
  revert i; decide +kernel

theorem mirrorA_twice (i : Fin 8) : mirrorA (mirrorA i) = i := by revert i; decide +kernel

/-- **It is the same ring, seen in the mirror.** -/
theorem the_ring_turned_about_is_the_ring_in_the_mirror (a : Bool) (s : Fin 8 → Bool) :
    backStep a (fun i => s (mirrorA i)) = fun i => eightStep a s (mirrorA i) := by
  have key : ∀ a b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      backStep a (fun i => ![b0, b1, b2, b3, b4, b5, b6, b7] (mirrorA i)) =
        fun i => eightStep a ![b0, b1, b2, b3, b4, b5, b6, b7] (mirrorA i) := by decide +kernel
  have e : s = ![s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7] := by funext i; fin_cases i <;> rfl
  rw [e]; exact key _ _ _ _ _ _ _ _ _

/-- **It holds still at the same four rests, and a knock takes it round them the other way.** -/
theorem turned_about_it_goes_back_by_one (k : Fin 4) :
    settle backStep (!(input k)) 5 (rest (k + 1)) = rest k ∧ backStep (!(input k)) (rest k) = rest k ∧
      number (rest k) = ⟨0, -1⟩ * number (rest (k + 1)) := by
  revert k; decide +kernel

/-- It is a solid: each of the six faces is flat, and every other mark lies strictly to one side of it. And the half
turn and the two mirrors of the wiring are a half turn and two mirrors of space. -/
theorem it_can_be_drawn :
    (∀ f ∈ faces, (∀ i, i ∈ f ↔ off f i = 0) ∧ ((∀ i, 0 ≤ off f i) ∨ ∀ i, off f i ≤ 0)) ∧
      (∀ i, drawn (half i) = (-(drawn i).1, -(drawn i).2.1, (drawn i).2.2)) ∧
      (∀ i, drawn (mirrorA i) = ((drawn i).1, -(drawn i).2.1, (drawn i).2.2)) ∧
      ∀ i, drawn (mirrorB i) = (-(drawn i).1, (drawn i).2.1, (drawn i).2.2) := by
  decide +kernel

/-- If the solid is drawn so that one mirror is a mirror of the drawing, the two edges that run both ways stand at
right angles. -/
theorem the_right_angle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Fin 8 → V)
    (T : V → V) (hT : Isometry T) (hP : ∀ i, T (P i) = P (mirrorA i)) :
    inner ℝ (P 2 - P 3) (P 6 - P 7) = 0 := by
  have h2 : ‖P 2 - P 6‖ = ‖P 2 - P 7‖ := by
    have := hT.dist_eq (P 2) (P 6); rw [hP, hP] at this; simpa [dist_eq_norm, mirrorA] using this.symm
  have h3 : ‖P 3 - P 6‖ = ‖P 3 - P 7‖ := by
    have := hT.dist_eq (P 3) (P 6); rw [hP, hP] at this; simpa [dist_eq_norm, mirrorA] using this.symm
  have e2 := congrArg (· ^ 2) h2
  have e3 := congrArg (· ^ 2) h3
  simp only [norm_sub_sq_real] at e2 e3
  simp only [inner_sub_left, inner_sub_right]
  linarith

theorem the_wiring_is_sixStep (a : Bool) (s : Fin 6 → Bool) (i : Fin 6) :
    sixStep a s i = !((takesKnockSix i && a) || (readsSix i).any s) := by
  fin_cases i <;> simp [sixStep, nor3, readsSix, takesKnockSix, Bool.and_assoc]

/-- The ring of six has no renaming that keeps its wiring but none: no half turn. -/
theorem the_ring_of_six_has_no_half_turn (p : Fin 6 → Fin 6) (hi : Function.Injective p)
    (hw : ∀ i j, p j ∈ readsSix (p i) ↔ j ∈ readsSix i) : p = id := by
  have hj : ∀ i j, decide (p j ∈ readsSix (p i)) = decide (j ∈ readsSix i) := fun i j => by simp only [hw]
  have h := grow_has_all (fun i j => decide (j ∈ readsSix i)) p hi hj (List.finRange 6) (List.nodup_finRange 6)
  have key : ∀ l ∈ grow (fun i j => decide (j ∈ readsSix i)) (List.finRange 6),
      l = (List.finRange 6).map (fun i => (i, id i)) := by decide +kernel
  funext i
  have := List.map_inj_left.1 (key _ h) i (List.mem_finRange i); simpa using this

end APFSib.Solid

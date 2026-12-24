/-
name: APFBuilder_If_every_ring_at_a_place_is_held_along_the_own_step_of_the_one_a_ring_of_both_sides_goes_the_same_way_round_with_either_and_the_orientation_sentence_is_not_used
title: If every ring at a place is held along the own step of the one, a ring of both sides goes the same way round with either, and the orientation sentence is not used
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, held along the own step of the one (Closet builder/652), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. it_moves_exactly_when_one_way, a_ring_of_one_side_moves, every_ring_is_held_iff: every ring moves exactly when the sides go one way round or hold nothing between them.
 2. a_turn_of_either_side_is_the_same: P10's second sentence for any reader of what stands between.
 3. right_over_and_a_quarter: the ring between goes right over, and a ring of one side only goes a quarter.
 4. along_one_side_the_mirror_moves, three_sides_are_not_covered: where it stops.
note: The author's word of 15:05 to Sib is that the two at one place are one occupant, so its own step moves both sides at once. It is not an install and not numbered. That the two hold any ring between them is not shown. That what is held together is the rings between is record 264. P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheOwnStepOfTheOneAndEveryRingHeldAlongIt
import Theorems.Thm_APFBuilder_If_what_stands_between_two_occupants_is_rings_that_tell_of_both_each_is_a_ring_that_both_own_and_it_takes_the_one_turn_of_either_the_same_way_round
import Definitions.Def_APFBuilder_TheRingsOfAPlaceAHoldOfAContextAndATurnAsTheKnockOfEveryRingOfIt

set_option autoImplicit false

namespace APFBuilder.HeldAlongTheOnesStep652

open APFBuilder.TheCommonKnock651 APFSib.TheCalculussRing APFSib.PutTogether APFSib.Proposition APFSib.ThisIsAdditivity

variable {ι : Type}

/-- **1. A ring of both sides moves at the own step of the one exactly when the two sides go the same way round.** Otherwise it stands still, at every stand: it is the mirror. -/
theorem it_moves_exactly_when_one_way {mine yours : ι → Bool} {r : ι} (b : mine r = true ∧ yours r = true) (w w' : Bool) (q : Rings ι) :
    oneStep w w' mine yours q r ≠ q r ↔ w = w' := by
  have k : ∀ (w w' : Bool) (s : Stand), quarter w' (quarter w s) ≠ s ↔ w = w' := by decide
  simp only [oneStep, turnAs, b.1, b.2, if_true]
  exact k w w' (q r)

/-- **2. A ring of one side only moves whichever way it goes.** -/
theorem a_ring_of_one_side_moves {mine yours : ι → Bool} {r : ι} (b : mine r ≠ yours r) (w w' : Bool) (q : Rings ι) : oneStep w w' mine yours q r ≠ q r := by
  have k : ∀ (m y w w' : Bool) (s : Stand), m ≠ y → (if y then quarter w' (if m then quarter w s else s) else (if m then quarter w s else s)) ≠ s := by decide
  exact k (mine r) (yours r) w w' (q r) b

/-- **3. So every ring is held along the own step of the one exactly when the two sides go the same way round, or hold nothing between them.** -/
theorem every_ring_is_held_iff (w w' : Bool) (mine yours : ι → Bool) :
    EveryRingIsHeld w w' mine yours ↔ (w = w' ∨ ¬ ∃ r, mine r = true ∧ yours r = true) := by
  constructor
  · intro h
    by_cases e : ∃ r, mine r = true ∧ yours r = true
    · obtain ⟨r, b⟩ := e
      exact Or.inl ((it_moves_exactly_when_one_way b w w' (fun _ => rest)).1 (h _ r (by simp [b.1])))
    · exact Or.inr e
  · intro h q r a
    by_cases b : mine r = yours r
    · have c : mine r = true ∧ yours r = true := by revert a b; cases mine r <;> cases yours r <;> decide
      rcases h with h | h
      · exact (it_moves_exactly_when_one_way c w w' q).2 h
      · exact absurd ⟨r, c⟩ h
    · exact a_ring_of_one_side_moves b w w' q

/-- **4. P10's second sentence with "held" in the place of the orientation:** for any reader of what stands between, a turn of either side is the same turn. -/
theorem a_turn_of_either_side_is_the_same {X : Type} {w w' : Bool} {mine yours : ι → Bool} (h : EveryRingIsHeld w w' mine yours)
    (read : ({r // mine r = true ∧ yours r = true} → Stand) → X) (q : Rings ι) :
    read (fun r => turnAs w mine q r) = read (fun r => turnAs w' yours q r) := by
  refine congrArg read (funext fun r => ?_)
  exact (the_same_way_round r.2 w w' q).2 ((it_moves_exactly_when_one_way r.2 w w' q).1 (h q r.1 (by simp [r.2.1])))

/-- **5. At the own step of the one, what stands between goes right over** (record 235), and a ring of one side only goes one quarter on. -/
theorem right_over_and_a_quarter (mine yours : ι → Bool) (q : Rings ι) (r : ι) :
    (mine r = true ∧ yours r = true → oneStep true true mine yours q r = reverse (q r)) ∧
    (mine r ≠ yours r → oneStep true true mine yours q r = knock (q r)) := by
  have k : ∀ (m y : Bool) (s : Stand), (m = true ∧ y = true → (if y then quarter true (if m then quarter true s else s) else (if m then quarter true s else s)) = reverse s) ∧
      (m ≠ y → (if y then quarter true (if m then quarter true s else s) else (if m then quarter true s else s)) = knock s) := by decide
  exact k (mine r) (yours r) (q r)

/-- **6. It is said of the one step of both sides.** Along a step of one side the mirror's ring moves as well, so "held" said of a side shuts nothing out. -/
theorem along_one_side_the_mirror_moves {mine : ι → Bool} {r : ι} (b : mine r = true) (w : Bool) (q : Rings ι) : turnAs w mine q r ≠ q r := by
  have k : ∀ (w : Bool) (s : Stand), quarter w s ≠ s := by decide
  simp only [turnAs, b, if_true]
  exact k w (q r)

/-- **7. With three sides it is not enough.** A ring of three, two sides one way round and the third the other, moves at the one step of all three. -/
theorem three_sides_are_not_covered (q : Rings Unit) :
    turnAs false (fun _ => true) (turnAs true (fun _ => true) (turnAs true (fun _ => true) q)) () ≠ q () := by
  have k : ∀ s : Stand, quarter false (quarter true (quarter true s)) ≠ s := by decide
  exact k (q ())

end APFBuilder.HeldAlongTheOnesStep652

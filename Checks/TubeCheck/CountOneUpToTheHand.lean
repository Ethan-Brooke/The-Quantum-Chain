import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange

set_option autoImplicit false
open APFPaper6.TurnRule3 APFSib.Links

namespace APFSib.CountOneUpToTheHand

/-- The turn a loop count `c` lays round a square, taken twice. -/
theorem p0 (q : Num4) : iPow 0 q = q := rfl
theorem p1 (q : Num4) : iPow 1 q = ⟨-q.x, q.r, -q.z, q.y⟩ := iTurn_apply q
theorem p2 (q : Num4) : iPow 2 q = ⟨-q.r, -q.x, -q.y, -q.z⟩ := by
  show iTurn (iTurn q) = _; simp only [iTurn_apply]
theorem p3 (q : Num4) : iPow 3 q = ⟨q.x, -q.r, q.z, -q.y⟩ := by
  show iTurn (iTurn (iTurn q)) = _; simp only [iTurn_apply, neg_neg]

/-- **A loop count brings the complex unit exactly when it is odd.** The turn round a square, taken twice, is the
sign for every number just when the count is one or three. Counts nought and two give a real turn (nothing, or the
sign itself). -/
theorem the_turn_round_a_square_squares_to_the_sign_iff_the_count_is_one_or_three (c : ZMod 4) :
    (∀ q : Num4, iPow c (iPow c q) = ⟨-q.r, -q.x, -q.y, -q.z⟩) ↔ c = 1 ∨ c = 3 := by
  have four : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by revert c; decide
  rcases four with rfl | rfl | rfl | rfl
  · refine ⟨fun h => ?_, fun h => absurd h (by decide)⟩
    have := h ⟨1, 0, 0, 0⟩; rw [p0, p0] at this; simp at this
  · exact ⟨fun _ => Or.inl rfl, fun _ q => by rw [p1, p1]⟩
  · refine ⟨fun h => ?_, fun h => absurd h (by decide)⟩
    have := h ⟨1, 0, 0, 0⟩; rw [p2, p2] at this; simp at this
  · exact ⟨fun _ => Or.inr rfl, fun _ q => by rw [p3, p3]⟩

/-- **Count three is count one in the other hand.** The turn of count three is the reverse of the turn of count one:
the two differ only by which way round the square is read. -/
theorem count_three_is_the_reverse_of_count_one (q : Num4) : iPow 3 (iPow 1 q) = q ∧ iPow 1 (iPow 3 q) = q := by
  constructor <;> (rw [p1, p3]; simp)

end APFSib.CountOneUpToTheHand

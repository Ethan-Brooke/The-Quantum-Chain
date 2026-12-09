import Definitions.Def_APFOne_TheOccupantWhereTheCoupledStepLives
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3
namespace APFOne
theorem turn_eq (q : Num4) : turnInPlace uTurn q = ⟨-q.x, q.r, -q.z, q.y⟩ := by
  ext <;> simp [turnInPlace, qmul, uTurn]

theorem turn_eq_zero_iff (q : Num4) : turnInPlace uTurn q = ⟨0, 0, 0, 0⟩ ↔ q = ⟨0, 0, 0, 0⟩ := by
  rw [turn_eq]
  constructor
  · intro h
    have h1 := congrArg Num4.r h; have h2 := congrArg Num4.x h
    have h3 := congrArg Num4.y h; have h4 := congrArg Num4.z h
    simp at h1 h2 h3 h4
    ext <;> simp [h1, h2, h3, h4]
  · intro h; subst h; rfl

theorem turnJ_zero : turnJ APFPaper6.TwoWaysGrid.zeroJ = APFPaper6.TwoWaysGrid.zeroJ := by
  simp [turnJ, APFPaper6.TwoWaysGrid.zeroJ, turn_eq]

theorem turn_partOn (s : Bool) (q : Num4) :
    turnInPlace uTurn (APFPaper6.MarkWorld.partOn s q) =
      APFPaper6.MarkWorld.partOn s (turnInPlace uTurn q) := by
  cases s <;> simp [APFPaper6.MarkWorld.partOn, turn_eq]

theorem turnJ_gainFirst (s : Bool) (J : APFPaper6.TwoWays.Joint2) :
    turnJ (APFPaper6.TwoWays.gainFirst s J) = APFPaper6.TwoWays.gainFirst s (turnJ J) := by
  cases s <;> simp [APFPaper6.TwoWays.gainFirst, turnJ, turn_eq]

theorem turnJ_gainSecond (s : Bool) (J : APFPaper6.TwoWays.Joint2) :
    turnJ (APFPaper6.TwoWays.gainSecond s J) = APFPaper6.TwoWays.gainSecond s (turnJ J) := by
  simp [APFPaper6.TwoWays.gainSecond, turnJ, turn_partOn]

theorem turnJ_gainPair (u : Bool) (J : APFPaper6.TwoWays.Joint2) :
    turnJ (APFPaper6.TwoWaysGrid.gainPair u J) = APFPaper6.TwoWaysGrid.gainPair u (turnJ J) := by
  cases u <;> simp [APFPaper6.TwoWaysGrid.gainPair, turnJ, turn_eq]

theorem turnJ_eq_zeroJ_iff (J : APFPaper6.TwoWays.Joint2) :
    turnJ J = APFPaper6.TwoWaysGrid.zeroJ ↔ J = APFPaper6.TwoWaysGrid.zeroJ := by
  rcases J with ⟨J1, J2⟩
  simp only [turnJ, APFPaper6.TwoWaysGrid.zeroJ, Prod.mk.injEq, turn_eq_zero_iff]

theorem sideOpen_turn (s : Bool) (q : Num4) :
    APFPaper6.MarkWorld.SideOpen s (turnInPlace uTurn q) ↔ APFPaper6.MarkWorld.SideOpen s q := by
  cases s <;> simp [APFPaper6.MarkWorld.SideOpen, turn_eq] <;> tauto

/-- 6a. The grid's turn commutes with every making of a way and of the pair. -/
theorem the_turn_commutes_with_every_making_of_the_grid :
    (∀ (w : Bool) (p : V3) (s : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField),
      turnField (APFPaper6.TwoWaysGrid.madeF w p s Ψ) =
        APFPaper6.TwoWaysGrid.madeF w p s (turnField Ψ)) ∧
    (∀ (p : V3) (u : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField),
      turnField (APFPaper6.TwoWaysGrid.madePairF p u Ψ) =
        APFPaper6.TwoWaysGrid.madePairF p u (turnField Ψ)) := by
  constructor
  · intro w p s Ψ
    funext p' q
    cases w
    · simp only [APFPaper6.TwoWaysGrid.madeF, APFPaper6.TwoWaysGrid.madeSecondF, turnField]
      split_ifs
      · exact turnJ_gainSecond s _
      · exact turnJ_zero
    · simp only [APFPaper6.TwoWaysGrid.madeF, APFPaper6.TwoWaysGrid.madeFirstF, turnField]
      split_ifs
      · exact turnJ_gainFirst s _
      · exact turnJ_zero
  · intro p u Ψ
    funext p' q
    simp only [APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, turnField]
    split_ifs
    · exact turnJ_gainPair u _
    · exact turnJ_zero

/-- 6b. Every side the grid can gain is open or shut after the turn as it was before. -/
theorem what_the_grid_can_gain_is_the_same_after_the_turn :
    (∀ (w : Bool) (p : V3) (s : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField),
      APFPaper6.TwoWaysGrid.openAt w p s (turnField Ψ) ↔ APFPaper6.TwoWaysGrid.openAt w p s Ψ) ∧
    (∀ (p : V3) (u : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField),
      APFPaper6.TwoWaysGrid.openPairAt p u (turnField Ψ) ↔ APFPaper6.TwoWaysGrid.openPairAt p u Ψ) := by
  constructor
  · intro w p s Ψ
    cases w
    · simp only [APFPaper6.TwoWaysGrid.openAt, APFPaper6.TwoWaysGrid.openSecondAt,
        APFPaper6.TwoWays.secondOpen, turnField, turnJ, sideOpen_turn]
    · simp only [APFPaper6.TwoWaysGrid.openAt, APFPaper6.TwoWaysGrid.openFirstAt, turnField, turnJ]
      cases s <;> simp only [APFPaper6.TwoWays.firstOpen, ne_eq, turn_eq_zero_iff]
  · intro p u Ψ
    simp only [APFPaper6.TwoWaysGrid.openPairAt, APFPaper6.TwoWaysGrid.pairOpen, turnField, ne_eq]
    rw [← turnJ_gainPair, turnJ_eq_zeroJ_iff]

/-- 6c. Every grid fragment runs after the coupled step exactly where it ran before. -/
theorem every_grid_fragment_runs_after_the_turn_exactly_where_it_ran_before {c c' : GCtx}
    (f : APFPaper6.TiedGrid.Fr c c') (x : APFPaper6.TiedGrid.St) :
    APFPaper6.TiedGrid.runs f (x.1, turnField x.2) ↔ APFPaper6.TiedGrid.runs f x := by
  cases f with
  | rd => rfl
  | rdPair => rfl
  | mk w p s => exact (what_the_grid_can_gain_is_the_same_after_the_turn.1 w p s x.2)
  | mkPair p u => exact (what_the_grid_can_gain_is_the_same_after_the_turn.2 p u x.2)
  | tick1 => rfl
  | tick2 => rfl

/-- 6d. Four turns bring the field back. -/
theorem four_turns_bring_the_field_back (Ψ : APFPaper6.TwoWaysGrid.JField) :
    turnField (turnField (turnField (turnField Ψ))) = Ψ := by
  funext p q
  simp only [turnField, turnJ, turn_eq]
  rcases Ψ p q with ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
  simp
end APFOne

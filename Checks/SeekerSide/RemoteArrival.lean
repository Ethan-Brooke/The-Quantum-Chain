import SignSchedule

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside (twoModulators)
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.SignSchedule
open APFOne.TicksBeforePair (site low high twiceSinglet)

namespace APFOne.RemotePreparation

/-- The same two remote packets as JointTicks.field, with the common local
singlet removed. The original writer and the keeper still sample the same site. -/
def field (b : Bool) : JField := fun p q =>
  if (p = low ∧ q = high) ∨ (p = high ∧ q = low) then JointTicks.remoteJoint true true b else zeroJ

theorem original_off_site (b : Bool) (p q : V3) (away : ¬ (p = site ∧ q = site)) :
    field b p q = JointTicks.field true true b p q := by simp [field,JointTicks.field,away]

noncomputable def start (b : Bool) : St gTwo := ((fun _ => false,field b),(occTwo site).2)
noncomputable def atRead (n m : Nat) (b : Bool) : St gTwo :=
  ((fun _ => false,secondN m 0 (firstN n 0 (field b))),(occTwo site).2)

private theorem possible_count (n : Nat) (bound : n ≤ 6) (h : (0 : Fin 3) = advance n 0) :
    n = 0 ∨ n = 3 ∨ n = 6 := by
  have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases casesN with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | exact absurd h (by decide)

/-- Exhaust every allocation through six native ticks which returns to the
original two headings. Only the balanced route on the reinforcing preparation
can open the original writer. -/
theorem guard_upto_six {w : Word TiedGrid.Fr (0,0) (0,0)} {n m : Nat} (h : GridTicks w n m)
    (bound : n + m ≤ 6) (b : Bool) :
    runs (writer site) (atRead n m b) ↔ n = 3 ∧ m = 3 ∧ b = true := by
  obtain ⟨ha,hb⟩ := headings h
  have a := possible_count n (by omega) ha
  have d := possible_count m (by omega) hb
  change (gainPair false (secondN m 0 (firstN n 0 (field b)) site site) ≠ zeroJ) ↔ _
  rcases a with rfl|rfl|rfl <;> rcases d with rfl|rfl|rfl
  all_goals first | exact absurd bound (by decide) | skip
  all_goals cases b
  all_goals first
    | change (gainPair false zeroJ ≠ zeroJ) ↔ _; decide
    | change (gainPair false twiceSinglet ≠ zeroJ) ↔ _; decide

#print axioms original_off_site
#print axioms guard_upto_six
end APFOne.RemotePreparation

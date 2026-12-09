import RemotePreparation

set_option autoImplicit false
set_option maxRecDepth 12000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside (twoModulators)
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.SignSchedule
open APFOne.TicksBeforePair (site low high)

namespace APFOne.SeedParity

def coordSum (p : V3) : ℤ := p.x + p.y + p.z

/-- Agreement everywhere in one parity sector of the first way's grid. -/
def agree (s : ℤ) (f g : JField) : Prop :=
  ∀ p q, (coordSum p + s) % 2 = 0 → f p q = g p q

private theorem neighbors (k : Fin 3) (p : V3) :
    coordSum (MarkGrid.ahead k p) = coordSum p + 1 ∧
    coordSum (MarkGrid.behind k p) = coordSum p - 1 := by
  obtain ⟨v,h⟩ := k
  have casesK : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases casesK with rfl|rfl|rfl <;> dsimp [MarkGrid.ahead,MarkGrid.behind,coordSum] <;> omega

private theorem first_step (s : ℤ) (k : Fin 3) (f g : JField) (h : agree s f g) :
    agree (s+1) (tickFirst k f) (tickFirst k g) := by
  intro p q parity
  obtain ⟨a,b⟩ := neighbors k p
  have ha := h (MarkGrid.ahead k p) q (by rw [a]; omega)
  have hb := h (MarkGrid.behind k p) q (by rw [b]; omega)
  simp only [tickFirst,MarkGrid.tickField,ha,hb]

private theorem second_step (s : ℤ) (k : Fin 3) (f g : JField) (h : agree s f g) :
    agree s (tickSecond k f) (tickSecond k g) := by
  intro p q parity
  have eq (r : V3) := h p r parity
  simp only [tickSecond,MarkGrid.tickField,eq]

private theorem first_moves (n : Nat) (k : Fin 3) (s : ℤ) (f g : JField) (h : agree s f g) :
    agree (s + n) (firstN n k f) (firstN n k g) := by
  induction n generalizing k s f g with
  | zero => simpa only [Nat.cast_zero,add_zero,firstN] using h
  | succ n ih =>
    rw [show s + ((n+1 : Nat) : ℤ) = (s+1) + n by omega]
    exact ih (k+1) (s+1) _ _ (first_step s (k+1) f g h)

private theorem second_moves (m : Nat) (k : Fin 3) (s : ℤ) (f g : JField) (h : agree s f g) :
    agree s (secondN m k f) (secondN m k g) := by
  induction m generalizing k f g with
  | zero => exact h
  | succ m ih => exact ih (k+1) _ _ (second_step s (k+1) f g h)

abbrev sample (n m : Nat) (f : JField) := secondN m 0 (firstN n 0 f) site site

theorem same_sample (n m : Nat) (s : ℤ) (f g : JField) (h : agree s f g)
    (arrives : (s + n) % 2 = 0) : sample n m f = sample n m g := by
  have all := second_moves m 0 (s+n) _ _ (first_moves n 0 s f g h)
  exact all site site (by simpa only [show coordSum site = 0 from rfl,zero_add] using arrives)

private theorem even_source (a b : Bool) : agree 0 (JointTicks.field true true a) (JointTicks.field true true b) := by
  intro p q parity
  have lo : p ≠ low := fun eq => by subst p; exact absurd parity (by decide)
  have hi : p ≠ high := fun eq => by subst p; exact absurd parity (by decide)
  simp [JointTicks.field,lo,hi]

private theorem odd_source (b : Bool) : agree 1 (JointTicks.field true true b) (RemotePreparation.field b) := by
  intro p q parity
  have away : p ≠ site := fun eq => by subst p; exact absurd parity (by decide)
  exact (RemotePreparation.original_off_site b p q (fun h => away h.1)).symm

theorem even_signs_agree (n m : Nat) (even : (n : ℤ) % 2 = 0) (a b : Bool) :
    sample n m (JointTicks.field true true a) = sample n m (JointTicks.field true true b) :=
  same_sample n m 0 _ _ (even_source a b) (by omega)

theorem odd_seed_removal (n m : Nat) (odd : (n : ℤ) % 2 ≠ 0) (b : Bool) :
    sample n m (JointTicks.field true true b) = sample n m (RemotePreparation.field b) :=
  same_sample n m 1 _ _ (odd_source b) (by omega)

#print axioms same_sample
#print axioms even_signs_agree
#print axioms odd_seed_removal

end APFOne.SeedParity

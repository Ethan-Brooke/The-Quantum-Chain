import CoreFamily
set_option autoImplicit false
namespace Seeker.Core
open Seeker.RingTest APFPaper5.K1.SideAndRing APFOne.FamilyOnTheRing

-- One more common knock. Resting a settled ring does not change it.
def advance (c : Ctx2) : Ctx2 := (knock c.1,knock c.2)
def turn (L : Family) := L.map advance
def second (L : Family) : Prop := ∃ c ∈ L, sustained c.2

-- A temporal relation on the resulting histories. It is not assumed to be an allowed family count.
def aligned (L : Family) := second L ∧ second (turn L) ∧ onWire (turn L)
def cycle (L : Family) := aligned L ∨ aligned (turn L) ∨
  aligned (turn (turn L)) ∨ aligned (turn (turn (turn L)))

theorem fourth (z : St) (h : held z) : knock (knock (knock (knock z))) = z := by
  rw [← normal z h]
  generalize readD z = x
  simp only [(stateFacts _).2.2]
  obtain ⟨i,j⟩ := x
  cases i <;> cases j <;> rfl

theorem fourTurns (L : Family) (h : ∀ c ∈ L, held c.1 ∧ held c.2) :
    turn (turn (turn (turn L))) = L := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    have hc := h c (by simp)
    have he : advance (advance (advance (advance c))) = c := by
      simp only [advance, fourth _ hc.1,fourth _ hc.2]
    change advance (advance (advance (advance c))) :: turn (turn (turn (turn L))) = c :: L
    rw [he,ih (fun d m => h d (List.mem_cons_of_mem _ m))]

theorem sameFrame (L : Family) (h : ∀ c ∈ L, held c.1 ∧ held c.2) :
    cycle (turn L) ↔ cycle L := by
  unfold cycle
  rw [fourTurns L h]
  tauto

theorem heldWindow (x : D) : sustained (state x) ↔ x = a := by
  rw [exactWire _ (stateFacts x).1,(stateFacts x).2.1,twoRests]

theorem commonClock :
    (¬ second (turn F) ∧ ¬ second (turn (turn F)) ∧ second (turn (turn (turn F))) ∧ second F) ∧
    (¬ second (turn G) ∧ ¬ second (turn (turn G)) ∧ second (turn (turn (turn G))) ∧ second G) := by
  simp [second,F,G,turn,advance,(stateFacts _).2.2,heldWindow,J,a,b]

theorem firstClock :
    (onWire F ∧ ¬ onWire (turn F) ∧ onWire (turn (turn F)) ∧ ¬ onWire (turn (turn (turn F)))) ∧
    (¬ onWire G ∧ onWire (turn G) ∧ ¬ onWire (turn (turn G)) ∧ onWire (turn (turn (turn G)))) := by
  simp [onWire,F,G,turn,advance,(stateFacts _).2.2,heldWindow,J,rev,a,b]

theorem relativeSplit : cycle F ∧ ¬ cycle G := by
  have f := fourTurns F (fun c h => ⟨(inputsReady.1 c h).1,(inputsReady.1 c h).2.1⟩)
  have g := fourTurns G (fun c h => ⟨(inputsReady.2 c h).1,(inputsReady.2 c h).2.1⟩)
  obtain ⟨⟨f1,f2,f3,f0⟩,⟨g1,g2,g3,g0⟩⟩ := commonClock
  constructor
  · right; right; right
    unfold aligned
    rw [f]
    exact ⟨f3,f0,wireSeparation.1⟩
  · rintro (h | h | h | h)
    · exact g1 h.2.1
    · exact g1 h.1
    · exact g2 h.1
    · have bad := h.2.2
      rw [g] at bad
      exact wireSeparation.2 bad

theorem relativeNotNumber :
    ¬ ∃ g : APFPaper6.TurnRule3.Num4 → Prop, ∀ L, ready L → (cycle L ↔ g (N L)) := by
  rintro ⟨g,h⟩
  have k := (h F inputsReady.1).mp relativeSplit.1
  rw [outcomes.1,← outcomes.2.1] at k
  exact relativeSplit.2 ((h G inputsReady.2).mpr k)

-- Distinguish the two definitions of access. The following is an off-rest reading.
def during (L : Family) (n : Nat) : Nat :=
  (L.map (fun c => if trace c.1 3 n then 1 else 0) : List Nat).sum

theorem transient :
    during F 0 = 1 ∧ during G 0 = 1 ∧ during F 1 = 1 ∧ during G 1 = 1 ∧
    during F 2 = 0 ∧ during G 2 = 1 ∧ during F 4 = 1 ∧ during G 4 = 1 := by decide

end Seeker.Core
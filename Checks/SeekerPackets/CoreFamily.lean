import CorePlace
set_option autoImplicit false
namespace Seeker.Core
open Seeker.RingTest APFPaper5.K1.SideAndRing APFClosedWorld.Occupant
open APFPaper5.K2.KeptRecordOnAStretch APFOne.FamilyOnTheRing

-- Before and after the first rest, four ticks of the second knock, then the second rest.
def wire (z : St) (t : Nat) := trace (knock z) 3 (min (t - 1) 4)
def sustained (z : St) := KeepsRecordOn (wire z) 0 7

theorem sevenSamples (z : St) : sustained z ↔ kept (knock z) 3 := by
  constructor
  · intro h t _ ht
    have u := h (t+1) (by omega) (by omega)
    simpa [wire, Nat.min_eq_left (show t ≤ 4 by omega)] using u
  · intro h t _ _
    exact h (min (t-1) 4) (by omega) (by omega)

theorem exactWire (z : St) (h : held z) :
    sustained z ↔ twice (readD z) :=
  (sevenSamples z).trans (throughMiddle z h).symm

theorem timing (z : St) :
    wire z 0 = (physical word z 1).2 3 ∧ wire z 1 = (physical word z 2).2 3 ∧
    wire z 5 = (physical word z 3).2 3 ∧ wire z 6 = (physical word z 4).2 3 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

-- All common schedules preserve opposite pairs.
theorem opposite (σ : Nat → Bool) (x : D) (t : Nat) :
    Q.run σ (rev x) t = rev (Q.run σ x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Place.run,Place.run,ih]
    cases h : σ t
    · rfl
    · change J (rev _) = rev (J _)
      simp [J,rev]

theorem oneAtRest (σ : Nat → Bool) (x : D) (t : Nat) (i : Bool) (hr : σ t = false) :
    Q.recordProfile (rev x) σ t i ↔ ¬ Q.recordProfile x σ t i := by
  rw [atRest,atRest,hr]
  unfold Place.outAt
  rw [opposite]
  cases i <;> simp [Q,restOrKnockPlace,rev]

def anyAt (L : Family) (σ : Nat → Bool) (t : Nat) (i : Bool) : Prop :=
  ∃ c ∈ L, Q.recordProfile (readD c.1) σ t i

theorem indistinguishableColumns (σ : Nat → Bool) (t : Nat) (i : Bool) :
    (anyAt F σ t i ↔ σ t = false) ∧ (anyAt G σ t i ↔ σ t = false) := by
  have e (x : D) :
      (Q.recordProfile x σ t i ∨ Q.recordProfile (rev x) σ t i) ↔ σ t = false := by
    constructor
    · rintro (r|r) <;> exact ((atRest _ _ _ _).mp r).1
    · intro r
      rw [oneAtRest _ _ _ _ r]
      exact Classical.em _
  simpa only [anyAt,F,G,List.mem_cons,List.not_mem_nil,or_false,or_and_right,
    exists_or,exists_eq_left,(stateFacts _).2.1] using And.intro (e a) (e b)

def sameRing (L : Family) : Prop := ∃ c ∈ L, twice (readD c.1)
def onWire (L : Family) : Prop := ∃ c ∈ L, sustained c.1

theorem separation : sameRing F ∧ ¬ sameRing G := by
  simp [sameRing,F,G,twoRests,(stateFacts _).2.1,rev,a,b]

theorem recorded (L : Family) (h : ready L) : onWire L ↔ sameRing L := by
  constructor
  · rintro ⟨c,m,k⟩
    exact ⟨c,m,(exactWire _ (h c m).1).mp k⟩
  · rintro ⟨c,m,k⟩
    exact ⟨c,m,(exactWire _ (h c m).1).mpr k⟩

theorem wireSeparation : onWire F ∧ ¬ onWire G := by
  rw [recorded _ inputsReady.1, recorded _ inputsReady.2]
  exact separation

theorem noColumnDecoder :
    ¬ ∃ g : ((Nat → Bool) → Nat → Bool → Prop) → Prop, ∀ L, ready L → (onWire L ↔ g (anyAt L)) := by
  rintro ⟨g,h⟩
  have e : anyAt F = anyAt G := by
    funext σ t i
    obtain ⟨r,s⟩ := indistinguishableColumns σ t i
    exact propext (r.trans s.symm)
  have k := (h F inputsReady.1).mp wireSeparation.1
  rw [e] at k
  exact wireSeparation.2 ((h G inputsReady.2).mpr k)

theorem noNumberDecoder :
    ¬ ∃ g : APFPaper6.TurnRule3.Num4 → Prop, ∀ L, ready L → (onWire L ↔ g (N L)) := by
  rintro ⟨g,h⟩
  have k := (h F inputsReady.1).mp wireSeparation.1
  rw [outcomes.1,← outcomes.2.1] at k
  exact wireSeparation.2 ((h G inputsReady.2).mpr k)

end Seeker.Core

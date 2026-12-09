import CoreTrace
import Definitions.Def_APFClosedWorld_UnderCalls44And45AsNamedHypothesesAPlaceWithKindsOfStepItsMarksReadAsVariablesAndTheOccupantsOwnStepsAsAStructure

set_option autoImplicit false
namespace Seeker.Core
open Seeker.RingTest APFPaper5.K1.SideAndRing APFClosedWorld.Occupant
open APFPaper5.K2.KeptRecordOnAStretch

-- An arbitrary substrate, not necessarily a ring or an injective output map.
theorem commonWord {X K : Type} (P : Place X K) (ok : OccupantSteps P)
    (σ : Nat → K) (x y : X) (t : Nat) :
    P.out (P.run σ x t) = P.out (P.run σ y t) ↔ P.out x = P.out y := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Place.run,Place.run]
    rcases ok.rest_or_reentry (σ t) with r | r
    · rw [r,r]; exact ih
    · rw [r,r]
      have inj (u v : D) : J u = J v ↔ u = v := by simp [J,Prod.ext_iff,and_comm]
      exact (inj _ _).trans ih

theorem noFixedWord {X K : Type} (P : Place X K) (ok : OccupantSteps P)
    (embed : D → X) (e : ∀ x, P.out (embed x) = x) (σ : Nat → K) (t : Nat) :
    ¬ ∀ x, P.out (P.run σ (embed x) t) = readD (respond a (state x)) := by
  intro h
  have bad := (commonWord P ok σ (embed a) (embed b) t).mp (by
    rw [h,h,fixedTapFailsAndMerges.2.2])
  rw [e,e] at bad
  exact (by decide : a ≠ b) bad

abbrev Q := restOrKnockPlace
theorem allowed : OccupantSteps Q := by
  have e : ∀ k : Bool, Q.Rests k ∨ Q.ReEnters k := by
    intro k
    cases k
    · exact Or.inl (fun _ => rfl)
    · exact Or.inr (fun _ => rfl)
  refine ⟨e,?_⟩
  intro k x y h
  change x = y at h
  rw [h]

-- Fixed schedule knock, rest, knock, rest. The tail rests.
def word (t : Nat) : Bool := decide (t = 0 ∨ t = 2)
def physical (σ : Nat → Bool) (z : St) : Nat → St
  | 0 => z
  | t+1 => if σ t then knock (physical σ z t) else physical σ z t

theorem tracks (σ : Nat → Bool) (x : D) (t : Nat) :
    physical σ (state x) t = state (Q.run σ x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [physical,ih,Place.run]
    cases h : σ t
    · rfl
    · exact (stateFacts _).2.2

theorem atRest (x : D) (σ : Nat → Bool) (i : Bool) (t : Nat) :
    Q.recordProfile x σ t i ↔ σ t = false ∧ Q.outAt σ x i t = true := by
  have r : Q.RestsAt σ x t ↔ σ t = false := by
    unfold Place.RestsAt
    rw [Place.run]
    cases h : σ t
    · simp [Q,restOrKnockPlace,APFClosedWorld.RestOrKnock.stepBy]
    · change J (Q.run σ x t) = Q.run σ x t ↔ true = false
      generalize Q.run σ x t = u
      obtain ⟨a',b'⟩ := u
      cases a' <;> cases b' <;> decide
  constructor
  · rintro ⟨h,k⟩
    exact ⟨r.mp h,k t le_rfl (by omega)⟩
  · rintro ⟨h,k⟩
    refine ⟨r.mpr h,?_⟩
    intro n lo hi
    have he := r.mpr h
    unfold Place.RestsAt at he
    rcases (show n = t ∨ n = t+1 by omega) with rfl | rfl
    · exact k
    · unfold Place.outAt
      rw [he]
      exact k

def twice (x : D) : Prop := Q.recordProfile x word 1 false ∧ Q.recordProfile x word 3 false

theorem twoRests (x : D) : twice x ↔ x = a := by
  unfold twice
  rw [atRest,atRest]
  obtain ⟨r,s⟩ := x
  cases r <;> cases s <;> decide

theorem sourceSlot (z : St) (h : held z) :
    twice (readD z) ↔ z.2 5 = true := by
  rw [twoRests]
  exact (existingMarks z h a).symm

theorem throughMiddle (z : St) (h : held z) :
    twice (readD z) ↔ kept (knock z) 3 :=
  (sourceSlot z h).trans (slotFiveOnThree z h).symm

theorem noRestNoProfile (x : D) (t : Nat) (i : Bool) :
    ¬ Q.recordProfile x (fun _ => true) t i := by simp [atRest]

end Seeker.Core

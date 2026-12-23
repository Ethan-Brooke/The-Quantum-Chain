/-
name: APFBuilder_whatever_the_held_rings_are_made_of_what_can_follow_is_read_off_their_outputs_and_the_records_kept_and_the_common_knock_leaves_the_object_as_it_is
title: Whatever the held rings are made of, what can follow is read off their outputs and the records kept, and the common knock leaves the object as it is
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 21 December 2026 (MSG builder 610), on the author's "yes" of 22:27 (record 250) and
 Sib 656 to 658; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Let rings be made of anything that has two outputs a ring, on which holds act as P2 says, and which meets every outputs. Then
    what can follow a state is what can follow its outputs, in Sib's world of held rings, with the same records kept.
 2. Two states with the same outputs and the same records are the same physical object. What else the rings are made of is told by
    nothing.
 3. What can follow tells each reading apart. The state after the common knock is the same object. Every combination of sides of the
    readings is held by some state.
note: The first part of the rebuild of the occupant's context (MSG builder 609, item 1). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_HeldRingsMadeOfAnythingTheirStatesWhenAFragmentRunsAndWhatCanFollow

set_option autoImplicit false

namespace APFBuilder.OccupantRebuilt

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal)

theorem a_run_is_seen_as_a_run : ∀ {g h : ℕ} (w : Word Fr g h) (x : StM m g) (y : StM m h),
    Executes (stepM m) w x y → Executes step w (seen m x) (seen m y)
  | _, _, Word.nil _, x, y, e => by
      have e : x = y := e
      subst e; rfl
  | _, _, Word.cons (Fr.hold h) w, x, y, e => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := e
      refine ⟨seen m z, ⟨?_, hk⟩, a_run_is_seen_as_a_run w z y hw⟩
      rw [hz]; exact Prod.ext (m.acts _ h x.1) rfl
  | _, _, Word.cons (Fr.draw o) w, x, y, e => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := e
      refine ⟨seen m z, ⟨?_, hk⟩, a_run_is_seen_as_a_run w z y hw⟩
      rw [hz]; rfl

theorem a_run_seen_is_the_sight_of_a_run : ∀ {g h : ℕ} (w : Word Fr g h) (x : StM m g) (y : St h),
    Executes step w (seen m x) y → ∃ z : StM m h, Executes (stepM m) w x z ∧ seen m z = y
  | _, _, Word.nil _, x, y, e => ⟨x, rfl, e⟩
  | _, _, Word.cons (Fr.hold h) w, x, y, e => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := e
      have s : seen m ((m.act _ h x.1, x.2) : StM m _) = z := by
        rw [hz]; exact Prod.ext (m.acts _ h x.1) rfl
      obtain ⟨y', hy, e⟩ := a_run_seen_is_the_sight_of_a_run w (m.act _ h x.1, x.2) y (by rw [s]; exact hw)
      refine ⟨y', ⟨_, ⟨rfl, fun o ho => ?_⟩, hy⟩, e⟩
      have := hk o ho
      rw [← s] at this
      exact this
  | _, _, Word.cons (Fr.draw o) w, x, y, e => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := e
      have s : seen m ((x.1, insert o x.2) : StM m _) = z := by rw [hz]; rfl
      obtain ⟨y', hy, e⟩ := a_run_seen_is_the_sight_of_a_run w (x.1, insert o x.2) y (by rw [s]; exact hw)
      exact ⟨y', ⟨_, ⟨rfl, hk⟩, hy⟩, e⟩

/-- **1. What can follow a state is read off the outputs of its rings,** whatever the rings are made of. -/
theorem what_can_follow_is_read_off_the_outputs (g : ℕ) (x : StM m g) : CtM m eps C g x = Ct eps C g (seen m x) := by
  funext w
  refine propext ⟨?_, ?_⟩
  · rintro ⟨⟨y, hy⟩, hb⟩; exact ⟨⟨_, a_run_is_seen_as_a_run m w.2 x y hy⟩, hb⟩
  · rintro ⟨⟨y, hy⟩, hb⟩
    obtain ⟨z, hz, _⟩ := a_run_seen_is_the_sight_of_a_run m w.2 x y hy
    exact ⟨⟨z, hz⟩, hb⟩

/-- **2. So two states are the same object exactly when they are so with only their outputs in view.** -/
theorem same_object_iff (g : ℕ) (x y : StM m g) :
    APFB01.physicalClass (CtM m eps C g) x = APFB01.physicalClass (CtM m eps C g) y ↔
      APFB01.physicalClass (Ct eps C g) (seen m x) = APFB01.physicalClass (Ct eps C g) (seen m y) := by
  have a : ∀ (X Q : Type) (R : X → Q → Prop) (x y : X),
      APFB01.physicalClass R x = APFB01.physicalClass R y ↔ R x = R y := fun X Q R x y =>
    ⟨fun h => by
      have := congrArg (Quot.lift (fun z => R z) fun _ _ h => h) h
      exact this, fun h => Quot.sound h⟩
  rw [a, a, what_can_follow_is_read_off_the_outputs, what_can_follow_is_read_off_the_outputs]

/-- **3. Two states whose rings have the same outputs, with the same records kept, are the same object.** What else the
rings are made of is told by nothing. -/
theorem the_outputs_and_the_records_are_all_there_is (g : ℕ) (x y : StM m g) (h : seen m x = seen m y) :
    APFB01.physicalClass (CtM m eps C g) x = APFB01.physicalClass (CtM m eps C g) y := by
  rw [same_object_iff, h]

variable (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

include hC in
/-- **4. What can follow tells each reading apart.** -/
theorem each_reading_is_fixed (g : ℕ) (o : Rd g) (x y : StM m g) (h : CtM m eps C g x = CtM m eps C g y) :
    readAgainst (m.outs g x.1) o = readAgainst (m.outs g y.1) o := by
  rw [what_can_follow_is_read_off_the_outputs, what_can_follow_is_read_off_the_outputs] at h
  exact each_reading_is_fixed_by_what_can_follow eps C hC g o (seen m x) (seen m y) h

theorem the_common_hold_is_the_common_knock (n : ℕ) (o : Outs n) : (commonHold n).act o = cknock o := by
  funext p; obtain ⟨r, b⟩ := p
  cases b <;> simp [commonHold, Hold.act, mono, cknock]

/-- **5. The state after the common knock is the same object.** -/
theorem the_common_knock_leaves_the_object (g : ℕ) (x : StM m g) :
    APFB01.physicalClass (CtM m eps C g) (m.act g (commonHold (g + 1)) x.1, x.2) =
      APFB01.physicalClass (CtM m eps C g) x := by
  rw [same_object_iff]
  have : seen m ((m.act g (commonHold (g + 1)) x.1, x.2) : StM m g) = (cknock (seen m x).1, (seen m x).2) :=
    Prod.ext ((m.acts _ _ _).trans (the_common_hold_is_the_common_knock _ _)) rfl
  rw [this]
  exact the_common_knock_is_not_told eps C g (seen m x)

/-- **6. Every combination of sides of the listed outputs is held by some state** (B02). -/
theorem every_combination (g : ℕ) (v : Outs g) : ∃ x : m.X g, m.outs g x = place v ∧ readAgainst (m.outs g x) = v := by
  obtain ⟨x, hx⟩ := m.every g (place v)
  exact ⟨x, hx, by rw [hx]; exact every_combination_is_held v⟩

end APFBuilder.OccupantRebuilt

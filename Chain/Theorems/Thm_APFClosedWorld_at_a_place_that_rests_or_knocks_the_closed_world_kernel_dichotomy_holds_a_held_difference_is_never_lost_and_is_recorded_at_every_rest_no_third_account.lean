/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-06; not gated, not reviewed)
name: APFClosedWorld_at_a_place_that_rests_or_knocks_the_closed_world_kernel_dichotomy_holds_a_held_difference_is_never_lost_and_is_recorded_at_every_rest_no_third_account
title: At a place that rests or knocks, the closed-world kernel dichotomy holds: a held difference is never lost,
 it is recorded at every rest, and there is no third account. Phase D, step D2, with controls
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Paper 5 Supplement v7.33, lines 1425 to 1449 (the record functor Q; the closed-world
 kernel dichotomy; "A hidden third account would be unbooked debt"). Record 127 (calls 40 and 42). Record 122 and
 row 454 (a hold is a run of knocks). Record 124 under call 33 (record 125; row 461): a kept record is a mark that
 stays drawn, stretch by stretch. Row 464 (phase D at a held place). The author to this seat, 2026-12-06 18:48:
 "proceed" (D2).
status: PROVED in a supplied world (a place whose steps are rest and the knock). Not matched at a second seat.
statement: in words.
 1. Rest and the knock are one to one, so along every future a held difference is never lost. Under knocks alone
    the future is a run of knocks.
 2. At a rest an output keeps a record exactly when it is drawn; every committed record is a drawn mark of the
    held pair's own future (no phantom record); through two knocks in a row no output keeps a record.
 3. At every rest of every future every held difference shows in a committed record; the record profile is
    faithful on held pairs; the closed-world kernel dichotomy at a place; no third account.
 4. Controls. An erasing step (a third kind of step) loses a held difference along a future with no record of
    it. A hidden component that steers the step makes two states with one held pair differ in their records:
    the hidden third account.
note: At one place nothing held is record-null, because a rest commits every drawn output. The Supplement's
 record-null layer (Q generally not faithful; common phase, K3 clause 24) is not met at one place and needs more
 than one place, or futures that cannot rest. The dichotomy rests on the occupant's steps being rest and the
 knock (call 40) and on nothing but the marks steering them (calls 40 and 42); the controls show each. No lane.
 No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFClosedWorld_APlaceThatRestsOrKnocksItsFuturesAsSchedulesAndItsCommittedRecordsAsMarksThatStayDrawnThroughARest

set_option autoImplicit false

namespace APFClosedWorld.RestOrKnock

open APFPaper5.K2.RunOfKnocks
open APFPaper5.K2.KeptRecordOnAStretch

/-! ## 1. Rest and the knock lose nothing: a held difference stays held -/

theorem knock_injective : ∀ p q : Bool × Bool, knock p = knock q → p = q := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [knock]

theorem stepBy_injective (k : Bool) (p q : Bool × Bool) (h : stepBy k p = stepBy k q) : p = q := by
  cases k
  · simpa [stepBy] using h
  · exact knock_injective p q (by simpa [stepBy] using h)

theorem traj_injective (σ : Nat → Bool) : ∀ (t : Nat) (p q : Bool × Bool), traj σ p t = traj σ q t → p = q
  | 0, _, _, h => h
  | t + 1, p, q, h => traj_injective σ t p q (stepBy_injective (σ t) _ _ h)

/-- A held difference is never lost along any future of rests and knocks. -/
theorem a_held_difference_is_never_lost (σ : Nat → Bool) (p q : Bool × Bool) (hpq : p ≠ q) (t : Nat) :
    traj σ p t ≠ traj σ q t :=
  fun h => hpq (traj_injective σ t p q h)

/-- Under knocks alone the future is a run of knocks (row 454, row 464's held place). -/
theorem traj_all_knocks (p : Bool × Bool) : ∀ t : Nat, traj (fun _ => true) p t = knock^[t] p
  | 0 => rfl
  | t + 1 => by
      simp only [traj, stepBy, if_true, traj_all_knocks p t]
      rw [Function.iterate_succ_apply']

/-! ## 2. Records: at a rest a mark keeps a record exactly when it is drawn; two knocks keep none -/

theorem at_a_rest_a_record_is_kept_exactly_when_drawn (σ : Nat → Bool) (p : Bool × Bool) (i : Bool) (t : Nat)
    (hr : σ t = false) : KeepsRecordOn (outAt σ p i) t (t + 2) ↔ outAt σ p i t = true := by
  have hnext : traj σ p (t + 1) = traj σ p t := by simp [traj, stepBy, hr]
  unfold KeepsRecordOn StaysDrawnOn
  constructor
  · intro h
    exact h t (Nat.le_refl _) (by omega)
  · intro h s hs1 hs2
    have hs : s = t ∨ s = t + 1 := by omega
    rcases hs with rfl | rfl
    · exact h
    · simp only [outAt, hnext] at h ⊢
      exact h

/-- No phantom record: every committed record is a drawn mark of the held pair's own future. -/
theorem every_committed_record_is_a_drawn_mark (p : Bool × Bool) (σ : Nat → Bool) (t : Nat) (i : Bool)
    (h : recordProfile p σ t i) : outAt σ p i t = true :=
  h.2 t (Nat.le_refl _) (by omega)

/-- Through two knocks in a row no output keeps a record: while knocked, a difference is held, not recorded. -/
theorem through_two_knocks_no_record_is_kept (σ : Nat → Bool) (p : Bool × Bool) (i : Bool) (t : Nat)
    (h1 : σ t = true) (h2 : σ (t + 1) = true) : ¬ KeepsRecordOn (outAt σ p i) t (t + 3) := by
  intro h
  unfold KeepsRecordOn StaysDrawnOn at h
  have a0 := h t (Nat.le_refl _) (by omega)
  have a1 := h (t + 1) (by omega) (by omega)
  have a2 := h (t + 2) (by omega) (by omega)
  have e1 : traj σ p (t + 1) = knock (traj σ p t) := by simp [traj, stepBy, h1]
  have e2 : traj σ p (t + 2) = knock (knock (traj σ p t)) := by
    show stepBy (σ (t + 1)) (traj σ p (t + 1)) = _
    simp [stepBy, h2, e1]
  simp only [outAt, e1, e2] at a0 a1 a2
  generalize traj σ p t = r at a0 a1 a2
  obtain ⟨x, y⟩ := r
  cases i <;> cases x <;> cases y <;> simp_all [knock]

/-! ## 3. The closed-world kernel dichotomy at a place -/

theorem recordProfile_at_a_rest (σ : Nat → Bool) (p : Bool × Bool) (t : Nat) (i : Bool) (hr : σ t = false) :
    recordProfile p σ t i ↔ outAt σ p i t = true :=
  ⟨fun h => h.2 t (Nat.le_refl _) (by omega),
   fun h => ⟨hr, (at_a_rest_a_record_is_kept_exactly_when_drawn σ p i t hr).2 h⟩⟩

/-- At every rest of every future, every held difference shows in a committed record: some output keeps a
record from one held pair and not from the other. -/
theorem at_every_rest_every_held_difference_is_recorded (σ : Nat → Bool) (p q : Bool × Bool) (t : Nat)
    (hpq : p ≠ q) (hr : σ t = false) : ∃ i : Bool, ¬ (recordProfile p σ t i ↔ recordProfile q σ t i) := by
  have hne := a_held_difference_is_never_lost σ p q hpq t
  have hout : ∃ i : Bool, outAt σ p i t ≠ outAt σ q i t := by
    simp only [outAt]
    generalize traj σ p t = r at hne
    generalize traj σ q t = r' at hne
    obtain ⟨a, b⟩ := r
    obtain ⟨c, d⟩ := r'
    by_cases hac : a = c
    · refine ⟨true, ?_⟩
      intro hbd
      exact hne (Prod.ext hac (by simpa using hbd))
    · exact ⟨false, by simpa using hac⟩
  obtain ⟨i, hi⟩ := hout
  refine ⟨i, ?_⟩
  rw [recordProfile_at_a_rest σ p t i hr, recordProfile_at_a_rest σ q t i hr]
  intro hiff
  apply hi
  cases hp : outAt σ p i t <;> cases hq : outAt σ q i t <;> simp_all

/-- The record profile is faithful on held pairs: two held pairs have one record profile exactly when they are
one pair. -/
theorem recordProfile_eq_iff (p q : Bool × Bool) : recordProfile p = recordProfile q ↔ p = q := by
  constructor
  · intro h
    by_contra hpq
    obtain ⟨i, hi⟩ := at_every_rest_every_held_difference_is_recorded (fun _ => false) p q 0 hpq rfl
    apply hi
    rw [h]
  · rintro rfl
    rfl

/-- **The closed-world kernel dichotomy at a place that rests or knocks** (Paper 5 Supplement v7.33, lines
1433 to 1449, at one place): either some committed record of some future tells two held pairs apart, and then
they are different held pairs, or no committed record does, and then they are one pair and one record profile. -/
theorem closed_world_kernel_dichotomy_at_a_place (p q : Bool × Bool) :
    ((∃ (σ : Nat → Bool) (t : Nat) (i : Bool), ¬ (recordProfile p σ t i ↔ recordProfile q σ t i)) ∧ p ≠ q) ∨
    (recordProfile p = recordProfile q ∧ p = q) := by
  by_cases hpq : p = q
  · exact Or.inr ⟨by rw [hpq], hpq⟩
  · obtain ⟨i, hi⟩ := at_every_rest_every_held_difference_is_recorded (fun _ => false) p q 0 hpq rfl
    exact Or.inl ⟨⟨fun _ => false, 0, i, hi⟩, hpq⟩

/-- No third account: no two different held pairs share a record profile. -/
theorem no_third_account : ¬ ∃ p q : Bool × Bool, p ≠ q ∧ recordProfile p = recordProfile q := by
  rintro ⟨p, q, hpq, h⟩
  exact hpq ((recordProfile_eq_iff p q).1 h)

/-- The target of D2 together: along every future a held difference is never lost; at every rest it is
recorded; and the record profile is faithful on held pairs. -/
theorem closed_world_at_a_place_that_rests_or_knocks :
    (∀ (σ : Nat → Bool) (p q : Bool × Bool) (t : Nat), p ≠ q → traj σ p t ≠ traj σ q t) ∧
    (∀ (σ : Nat → Bool) (p q : Bool × Bool) (t : Nat), p ≠ q → σ t = false →
        ∃ i : Bool, ¬ (recordProfile p σ t i ↔ recordProfile q σ t i)) ∧
    (∀ p q : Bool × Bool, recordProfile p = recordProfile q ↔ p = q) :=
  ⟨fun σ p q t hpq => a_held_difference_is_never_lost σ p q hpq t,
   fun σ p q t hpq hr => at_every_rest_every_held_difference_is_recorded σ p q t hpq hr,
   recordProfile_eq_iff⟩

/-! ## 4. Controls -/

/-- Control for call 40: with a third kind of step, erasing, a held difference is lost along a future and no
committed record of it is ever made: the difference leaves both layers. -/
theorem control_call_40_an_erasing_step_loses_a_difference_unrecorded :
    ∃ σ : Nat → Step3,
      (∀ t : Nat, 1 ≤ t → traj3 σ (true, false) t = traj3 σ (false, false) t) ∧
      ∀ (t : Nat) (i : Bool), (recordProfile3 (true, false) σ t i ↔ recordProfile3 (false, false) σ t i) := by
  let σ : Nat → Step3 := fun t => if t = 0 then Step3.erase else Step3.rest
  have hz : ∀ (p : Bool × Bool) (t : Nat), traj3 σ p (t + 1) = (false, false) := by
    intro p t
    induction t with
    | zero => simp [traj3, σ, step3]
    | succ n ih =>
        show step3 (σ (n + 1)) (traj3 σ p (n + 1)) = _
        rw [ih]
        simp [σ, step3]
  have heq : ∀ t : Nat, 1 ≤ t → traj3 σ (true, false) t = traj3 σ (false, false) t := by
    intro t ht
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
    rw [hz, hz]
  refine ⟨σ, heq, ?_⟩
  intro t i
  cases t with
  | zero => simp [recordProfile3, σ]
  | succ n =>
      have ho : ∀ s : Nat, n + 1 ≤ s → outAt3 σ (true, false) i s = outAt3 σ (false, false) i s := by
        intro s hs
        simp only [outAt3, heq s (by omega)]
      unfold recordProfile3 KeepsRecordOn StaysDrawnOn
      constructor
      · rintro ⟨hr, h⟩
        exact ⟨hr, fun s h1 h2 => by rw [← ho s h1]; exact h s h1 h2⟩
      · rintro ⟨hr, h⟩
        exact ⟨hr, fun s h1 h2 => by rw [ho s h1]; exact h s h1 h2⟩

/-- Control for calls 40 and 42: a hidden component that steers the step gives a consequential difference
outside the held pair: two states with one held pair have different committed records. This is the
Supplement's hidden third account. -/
theorem control_a_hidden_steering_component_is_a_third_account :
    (true, (true, false)).2 = (false, (true, false)).2 ∧
    recordProfileH (true, (true, false)) ≠ recordProfileH (false, (true, false)) := by
  refine ⟨rfl, fun h => ?_⟩
  have hc := congrFun (congrFun (congrFun h (fun _ => false)) 1) true
  have hl : recordProfileH (true, (true, false)) (fun _ => false) 1 true := by
    refine ⟨rfl, fun s h1 h2 => ?_⟩
    have hs : s = 1 ∨ s = 2 := by omega
    rcases hs with rfl | rfl <;> rfl
  rw [hc] at hl
  have := hl.2 1 (Nat.le_refl _) (by omega)
  exact Bool.false_ne_true this

end APFClosedWorld.RestOrKnock

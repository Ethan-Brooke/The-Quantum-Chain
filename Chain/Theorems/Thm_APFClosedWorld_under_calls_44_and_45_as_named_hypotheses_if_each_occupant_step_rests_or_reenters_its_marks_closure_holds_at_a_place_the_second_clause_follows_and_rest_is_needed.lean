/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFClosedWorld_under_calls_44_and_45_as_named_hypotheses_if_each_occupant_step_rests_or_reenters_its_marks_closure_holds_at_a_place_the_second_clause_follows_and_rest_is_needed
title: Under calls 44 and 45 as named hypotheses: if each of the occupant's steps is a rest or a re-entry of its
 marks, closure holds at a place; the second clause of way (a) follows from the first; and the record half of
 closure also needs that the occupant can rest, which way (a) does not say
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Record 129 (calls 44 and 45, way (a), as worded in the PROPOSED_DIFF for revision
 2026-12-06.2). Record 130 (2026-12-07 06:49) on Sib's MSG 212, step 1: calls 44 and 45 carried as named
 hypotheses in Lean, not as inputs; the closed-world theorems read "if the occupant's steps are ..., then
 closure". Rows 464 and 466, whose worlds are instances here. The Paper 5 Supplement v7.33, lines 1425 to 1449
 (the record functor, the closed-world kernel dichotomy, the hidden third account, the record-null layer).
status: PROVED for a general place under named hypotheses. Not matched at a second seat.
statement: in words.
 1. The second clause of way (a) (nothing but the marks steers the steps) follows from the first read step by
    step (each kind of step is a rest or a re-entry).
 2. Under the second clause alone: the marks along every future, and the committed records, are read off the
    marks: no hidden third account.
 3. Under way (a): the marks along any future follow a schedule of rests and knocks that is the same from every
    state, and the committed records are row 466's at that schedule. So a held difference is never lost, and at
    every rest it is recorded.
 4. Under way (a) and CanRest: the record profile is faithful on held pairs; the closed-world kernel dichotomy;
    no third account. Rows 466 and 464 are instances: row 466's place meets way (a) and CanRest, and its run is
    row 466's trajectory; row 464's held place meets way (a).
 5. Under call 44 as a named hypothesis: every reading of the pair is a form evaluated at the valuation, and
    calling the other side of a distinction marked crosses its variable.
 6. Controls. A third kind of step (erasing) breaks way (a) and loses a difference. A hidden steering component
    breaks way (a) and gives two states with one held pair different records. The first clause read state by
    state, with the marks alone steering, still loses a held difference, so the step-by-step reading is the one
    that carries closure. A place whose only step is the knock meets way (a), cannot rest, and has two different
    held pairs with one record profile: the Supplement's record-null layer at one place.
note: The words "and nothing but its marks steers them" carry no weight beyond the first clause read step by
 step (1). The record half of closure needs a rest among the occupant's steps (4, and the knock-only control);
 way (a) does not say so, and row 466's world builds it in. Neither finding is an input; both bear on what
 wording an install would need. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFClosedWorld_UnderCalls44And45AsNamedHypothesesAPlaceWithKindsOfStepItsMarksReadAsVariablesAndTheOccupantsOwnStepsAsAStructure
import Theorems.Thm_APFClosedWorld_at_a_place_that_rests_or_knocks_the_closed_world_kernel_dichotomy_holds_a_held_difference_is_never_lost_and_is_recorded_at_every_rest_no_third_account
import Theorems.Thm_APFClosedWorld_at_a_held_place_under_B01_and_calls_38_40_42_the_physical_states_are_the_four_pairs_and_every_physical_fact_is_a_form_in_the_two_outputs_the_algebra_decides

set_option autoImplicit false

namespace APFClosedWorld.Occupant

open APFPaper5.K2.RunOfKnocks
open APFPaper5.K2.KeptRecordOnAStretch
open LawsOfForm

/-! ## 1. The second clause of way (a) follows from the first, read step by step -/

theorem steered_by_marks_of_rest_or_reentry {X K : Type} (P : Place X K)
    (h : ∀ k : K, P.Rests k ∨ P.ReEnters k) : P.SteeredByMarks := by
  intro k x y hxy
  rcases h k with hr | hr
  · rw [hr x, hr y, hxy]
  · rw [hr x, hr y, hxy]

/-- Way (a) holds as soon as each kind of step is a rest or a re-entry. -/
theorem occupantSteps_of_rest_or_reentry {X K : Type} (P : Place X K)
    (h : ∀ k : K, P.Rests k ∨ P.ReEnters k) : OccupantSteps P :=
  ⟨h, steered_by_marks_of_rest_or_reentry P h⟩

/-! ## 2. Under the second clause alone: no hidden third account -/

theorem marks_along_a_future_are_read_off_the_marks {X K : Type} (P : Place X K) (hs : P.SteeredByMarks)
    (σ : Nat → K) (x y : X) (hxy : P.out x = P.out y) : ∀ t : Nat, P.out (P.run σ x t) = P.out (P.run σ y t)
  | 0 => hxy
  | t + 1 => hs (σ t) _ _ (marks_along_a_future_are_read_off_the_marks P hs σ x y hxy t)

/-- The committed records of a state are read off its marks. -/
theorem records_are_read_off_the_marks {X K : Type} (P : Place X K) (hs : P.SteeredByMarks) (x y : X)
    (hxy : P.out x = P.out y) : P.recordProfile x = P.recordProfile y := by
  funext σ t i
  have hm := marks_along_a_future_are_read_off_the_marks P hs σ x y hxy
  have ho : P.outAt σ x i = P.outAt σ y i := by
    funext s
    simp only [Place.outAt, hm s]
  have hr : P.RestsAt σ x t ↔ P.RestsAt σ y t := by
    simp only [Place.RestsAt, hm (t + 1), hm t]
  simp only [Place.recordProfile, ho, hr]

/-- No hidden third account: two states with one held pair have one record profile. -/
theorem no_hidden_third_account {X K : Type} (P : Place X K) (hs : P.SteeredByMarks) :
    ¬ ∃ x y : X, P.out x = P.out y ∧ P.recordProfile x ≠ P.recordProfile y := by
  rintro ⟨x, y, hxy, hne⟩
  exact hne (records_are_read_off_the_marks P hs x y hxy)

/-! ## 3. Under way (a): the marks follow a schedule of rests and knocks -/

theorem knock_ne_self (p : Bool × Bool) : knock p ≠ p := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> simp [knock]

/-- A kind of step is not both a rest and a re-entry (at a place with a state). -/
theorem not_rests_and_reenters {X K : Type} (P : Place X K) (k : K) (x : X) :
    ¬ (P.Rests k ∧ P.ReEnters k) := by
  rintro ⟨h1, h2⟩
  exact knock_ne_self (P.out x) ((h2 x).symm.trans (h1 x))

/-- Under way (a), along any future the marks follow one schedule of rests and knocks, the same from every
state: the step is a knock exactly when its kind re-enters. -/
theorem marks_follow_a_schedule {X K : Type} (P : Place X K) (hO : OccupantSteps P) (σ : Nat → K) :
    ∃ τ : Nat → Bool, (∀ t : Nat, (τ t = false → P.Rests (σ t)) ∧ (τ t = true → P.ReEnters (σ t))) ∧
      ∀ (x : X) (t : Nat), P.out (P.run σ x t) = APFClosedWorld.RestOrKnock.traj τ (P.out x) t := by
  classical
  refine ⟨fun t => decide (P.ReEnters (σ t)), fun t => ⟨fun hf => ?_, fun ht => ?_⟩, ?_⟩
  · rcases hO.rest_or_reentry (σ t) with hr | hr
    · exact hr
    · simp [hr] at hf
  · exact of_decide_eq_true ht
  · intro x t
    induction t with
    | zero => rfl
    | succ n ih =>
        show P.out (P.step (σ n) (P.run σ x n)) =
          APFClosedWorld.RestOrKnock.stepBy (decide (P.ReEnters (σ n)))
            (APFClosedWorld.RestOrKnock.traj (fun t => decide (P.ReEnters (σ t))) (P.out x) n)
        rw [← ih]
        by_cases hk : P.ReEnters (σ n)
        · simp [APFClosedWorld.RestOrKnock.stepBy, hk, hk (P.run σ x n)]
        · rcases hO.rest_or_reentry (σ n) with hr | hr
          · simp [APFClosedWorld.RestOrKnock.stepBy, hk, hr (P.run σ x n)]
          · exact absurd hr hk

/-- Under way (a), the committed records at a place are row 466's committed records at the schedule. -/
theorem recordProfile_is_row_466s {X K : Type} (P : Place X K) (σ : Nat → K) (τ : Nat → Bool)
    (hτ : ∀ (x : X) (t : Nat), P.out (P.run σ x t) = APFClosedWorld.RestOrKnock.traj τ (P.out x) t)
    (x : X) (t : Nat) (i : Bool) :
    P.recordProfile x σ t i ↔ APFClosedWorld.RestOrKnock.recordProfile (P.out x) τ t i := by
  have ho : P.outAt σ x i = APFClosedWorld.RestOrKnock.outAt τ (P.out x) i := by
    funext s
    simp only [Place.outAt, APFClosedWorld.RestOrKnock.outAt, hτ x s]
  have hr : P.RestsAt σ x t ↔ τ t = false := by
    simp only [Place.RestsAt, hτ x (t + 1), hτ x t]
    show APFClosedWorld.RestOrKnock.stepBy (τ t) (APFClosedWorld.RestOrKnock.traj τ (P.out x) t) =
      APFClosedWorld.RestOrKnock.traj τ (P.out x) t ↔ τ t = false
    cases τ t
    · simp [APFClosedWorld.RestOrKnock.stepBy]
    · simp [APFClosedWorld.RestOrKnock.stepBy, knock_ne_self]
  simp only [Place.recordProfile, APFClosedWorld.RestOrKnock.recordProfile, ho, hr]

/-- Under way (a), a held difference is never lost along any future. -/
theorem a_held_difference_is_never_lost {X K : Type} (P : Place X K) (hO : OccupantSteps P) (σ : Nat → K)
    (x y : X) (hxy : P.out x ≠ P.out y) (t : Nat) : P.out (P.run σ x t) ≠ P.out (P.run σ y t) := by
  obtain ⟨τ, -, hτ⟩ := marks_follow_a_schedule P hO σ
  rw [hτ x t, hτ y t]
  exact APFClosedWorld.RestOrKnock.a_held_difference_is_never_lost τ _ _ hxy t

/-- Under way (a), at every rest of every future every held difference shows in a committed record. -/
theorem at_every_rest_every_held_difference_is_recorded {X K : Type} (P : Place X K) (hO : OccupantSteps P)
    (σ : Nat → K) (x y : X) (t : Nat) (hxy : P.out x ≠ P.out y) (hr : P.RestsAt σ x t) :
    ∃ i : Bool, ¬ (P.recordProfile x σ t i ↔ P.recordProfile y σ t i) := by
  obtain ⟨τ, -, hτ⟩ := marks_follow_a_schedule P hO σ
  have hrest : τ t = false := by
    have := hr
    simp only [Place.RestsAt, hτ x (t + 1), hτ x t] at this
    revert this
    show APFClosedWorld.RestOrKnock.stepBy (τ t) (APFClosedWorld.RestOrKnock.traj τ (P.out x) t) =
      APFClosedWorld.RestOrKnock.traj τ (P.out x) t → τ t = false
    cases τ t
    · intro _; rfl
    · intro h
      exact absurd h (by simpa [APFClosedWorld.RestOrKnock.stepBy] using knock_ne_self _)
  obtain ⟨i, hi⟩ :=
    APFClosedWorld.RestOrKnock.at_every_rest_every_held_difference_is_recorded τ _ _ t hxy hrest
  refine ⟨i, ?_⟩
  rw [recordProfile_is_row_466s P σ τ hτ x t i, recordProfile_is_row_466s P σ τ hτ y t i]
  exact hi

/-! ## 4. Under way (a) and a rest: the closed-world kernel dichotomy -/

/-- Under way (a), when the occupant can rest, the record profile is faithful on held pairs. -/
theorem recordProfile_eq_iff {X K : Type} (P : Place X K) (hO : OccupantSteps P) (hR : P.CanRest) (x y : X) :
    P.recordProfile x = P.recordProfile y ↔ P.out x = P.out y := by
  constructor
  · intro h
    by_contra hxy
    obtain ⟨k, hk⟩ := hR
    have hr : P.RestsAt (fun _ => k) x 0 := hk x
    obtain ⟨i, hi⟩ := at_every_rest_every_held_difference_is_recorded P hO (fun _ => k) x y 0 hxy hr
    exact hi (by rw [h])
  · exact records_are_read_off_the_marks P hO.steered_by_marks x y

/-- **The closed-world kernel dichotomy at a place, under calls 44 and 45 as named hypotheses**: either some
committed record of some future tells two states apart, and then their held pairs differ, or none does, and then
they hold one pair and have one record profile. -/
theorem closed_world_kernel_dichotomy {X K : Type} (P : Place X K) (hO : OccupantSteps P) (hR : P.CanRest)
    (x y : X) :
    ((∃ (σ : Nat → K) (t : Nat) (i : Bool), ¬ (P.recordProfile x σ t i ↔ P.recordProfile y σ t i)) ∧
        P.out x ≠ P.out y) ∨
    (P.recordProfile x = P.recordProfile y ∧ P.out x = P.out y) := by
  by_cases hxy : P.out x = P.out y
  · exact Or.inr ⟨(recordProfile_eq_iff P hO hR x y).2 hxy, hxy⟩
  · obtain ⟨k, hk⟩ := hR
    obtain ⟨i, hi⟩ := at_every_rest_every_held_difference_is_recorded P hO (fun _ => k) x y 0 hxy (hk x)
    exact Or.inl ⟨⟨fun _ => k, 0, i, hi⟩, hxy⟩

/-- No third account: no two states with different held pairs share a record profile. -/
theorem no_third_account {X K : Type} (P : Place X K) (hO : OccupantSteps P) (hR : P.CanRest) :
    ¬ ∃ x y : X, P.out x ≠ P.out y ∧ P.recordProfile x = P.recordProfile y := by
  rintro ⟨x, y, hxy, h⟩
  exact hxy ((recordProfile_eq_iff P hO hR x y).1 h)

/-- **Closure at a place, read as "if the occupant's steps are rest and re-entry, then closure"**: along every
future a held difference is never lost; at every rest it is recorded; the records are read off the marks; and,
if the occupant can rest, the record profile is faithful on held pairs. -/
theorem closure_at_a_place_under_way_a {X K : Type} (P : Place X K) (hO : OccupantSteps P) :
    (∀ (σ : Nat → K) (x y : X) (t : Nat), P.out x ≠ P.out y → P.out (P.run σ x t) ≠ P.out (P.run σ y t)) ∧
    (∀ (σ : Nat → K) (x y : X) (t : Nat), P.out x ≠ P.out y → P.RestsAt σ x t →
        ∃ i : Bool, ¬ (P.recordProfile x σ t i ↔ P.recordProfile y σ t i)) ∧
    (∀ x y : X, P.out x = P.out y → P.recordProfile x = P.recordProfile y) ∧
    (P.CanRest → ∀ x y : X, P.recordProfile x = P.recordProfile y ↔ P.out x = P.out y) :=
  ⟨fun σ x y t hxy => a_held_difference_is_never_lost P hO σ x y hxy t,
   fun σ x y t hxy hr => at_every_rest_every_held_difference_is_recorded P hO σ x y t hxy hr,
   fun x y hxy => records_are_read_off_the_marks P hO.steered_by_marks x y hxy,
   fun hR x y => recordProfile_eq_iff P hO hR x y⟩

/-! ## 5. Rows 466 and 464 are instances -/

theorem restOrKnockPlace_occupantSteps : OccupantSteps restOrKnockPlace :=
  occupantSteps_of_rest_or_reentry _ (fun k => by
    cases k
    · exact Or.inl (fun x => by simp [restOrKnockPlace, APFClosedWorld.RestOrKnock.stepBy])
    · exact Or.inr (fun x => by simp [restOrKnockPlace, APFClosedWorld.RestOrKnock.stepBy]))

theorem restOrKnockPlace_canRest : restOrKnockPlace.CanRest :=
  ⟨false, fun x => by simp [restOrKnockPlace, APFClosedWorld.RestOrKnock.stepBy]⟩

/-- Row 466's place runs as row 466's trajectory. -/
theorem restOrKnockPlace_run (σ : Nat → Bool) (p : Bool × Bool) :
    ∀ t : Nat, restOrKnockPlace.run σ p t = APFClosedWorld.RestOrKnock.traj σ p t
  | 0 => rfl
  | t + 1 => by
      show APFClosedWorld.RestOrKnock.stepBy (σ t) (restOrKnockPlace.run σ p t) = _
      rw [restOrKnockPlace_run σ p t]
      rfl

/-- Row 466's committed records are the general ones at its place. -/
theorem restOrKnockPlace_recordProfile (p : Bool × Bool) (σ : Nat → Bool) (t : Nat) (i : Bool) :
    restOrKnockPlace.recordProfile p σ t i ↔ APFClosedWorld.RestOrKnock.recordProfile p σ t i :=
  recordProfile_is_row_466s restOrKnockPlace σ σ
    (fun x s => restOrKnockPlace_run σ x s) p t i

/-- Row 464's held place meets way (a): its one kind of step is the re-entry. -/
theorem heldPlace_occupantSteps {X : Type} (P : APFClosedWorld.HeldPlace X) :
    OccupantSteps (heldPlaceAsPlace P) :=
  occupantSteps_of_rest_or_reentry _ (fun _ => Or.inr (fun x => P.step_is_knock x))

/-! ## 6. Call 44 as a named hypothesis -/

/-- Under call 44 at a place, every way of reading the pair is a form of the primary algebra, evaluated at the
valuation that reads the marks as variables. -/
theorem under_call_44_every_reading_of_the_pair_is_a_form {X : Type} (out : X → Bool × Bool)
    (ρ : X → Nat → Bool) (hρ : ReadsMarksAsVariables out ρ) (g : Bool × Bool → Bool) (x : X) :
    eval (ρ x) (APFClosedWorld.formOf g) = g (out x) := by
  have hc : eval (ρ x) (APFClosedWorld.formOf g) = eval (APFClosedWorld.outVal (out x)) (APFClosedWorld.formOf g) :=
    APFB02.UnderCall38.eval_congr _ _ _ (fun v hv => by
      rcases APFClosedWorld.freeVars_formOf g v hv with rfl | rfl
      · simp [APFClosedWorld.outVal, hρ.first x]
      · simp [APFClosedWorld.outVal, hρ.second x])
  rw [hc, APFClosedWorld.eval_formOf]

/-- Call 44's last sentence: calling the other side of a distinction marked crosses its variable. -/
theorem the_other_side_called_marked_crosses_the_variable (ρ : Nat → Bool) (n : Nat) (e : Expr) :
    eval (otherSide ρ n) e = eval ρ (replaceVar n (Expr.cross (Expr.var n)) e) := by
  rw [replaceVar, LawsOfForm.Proof.eval_subst]
  congr 1
  funext m
  by_cases h : m = n
  · subst h
    simp [otherSide, eval]
  · simp [otherSide, eval, h]

/-! ## 7. Controls -/

/-- Control: a third kind of step, erasing, breaks way (a), and along a future of erasing two different held
pairs become one. -/
theorem control_an_erasing_step_breaks_way_a_and_loses_a_difference :
    ¬ OccupantSteps erasingPlace ∧
    erasingPlace.out (erasingPlace.run (fun _ => APFClosedWorld.RestOrKnock.Step3.erase) (true, false) 1) =
      erasingPlace.out (erasingPlace.run (fun _ => APFClosedWorld.RestOrKnock.Step3.erase) (false, false) 1) := by
  refine ⟨fun h => ?_, rfl⟩
  rcases h.rest_or_reentry APFClosedWorld.RestOrKnock.Step3.erase with hr | hr
  · have := hr (true, false)
    simp [erasingPlace, APFClosedWorld.RestOrKnock.step3] at this
  · have := hr (false, false)
    simp [erasingPlace, APFClosedWorld.RestOrKnock.step3, knock] at this

/-- Control: a hidden component that steers the step breaks way (a), and two states with one held pair have
different committed records: the hidden third account. -/
theorem control_a_hidden_steering_component_breaks_way_a_and_is_a_third_account :
    ¬ OccupantSteps steeredPlace ∧
    steeredPlace.out (true, (true, false)) = steeredPlace.out (false, (true, false)) ∧
    steeredPlace.recordProfile (true, (true, false)) ≠ steeredPlace.recordProfile (false, (true, false)) := by
  refine ⟨fun h => ?_, rfl, fun h => ?_⟩
  · have := h.steered_by_marks false (true, (true, false)) (false, (true, false)) rfl
    simp [steeredPlace, APFClosedWorld.RestOrKnock.stepBy, knock] at this
  · have hc := congrFun (congrFun (congrFun h (fun _ => false)) 0) false
    have hl : steeredPlace.recordProfile (false, (true, false)) (fun _ => false) 0 false := by
      refine ⟨rfl, fun s h1 h2 => ?_⟩
      have hs : s = 0 ∨ s = 1 := by omega
      rcases hs with rfl | rfl <;> rfl
    rw [← hc] at hl
    exact absurd hl.1 (by simp [Place.RestsAt, Place.run, steeredPlace, APFClosedWorld.RestOrKnock.stepBy, knock])

/-- Control: the first clause read state by state, with the marks alone steering, does not carry closure: a
held difference is lost along a future of one kind of step. -/
theorem control_the_first_clause_read_state_by_state_loses_a_difference :
    mixedPlace.EachStepAtEachStateRestsOrReenters ∧ mixedPlace.SteeredByMarks ∧
    (false, true) ≠ (false, false) ∧
    mixedPlace.out (mixedPlace.run (fun _ => false) (false, true) 1) =
      mixedPlace.out (mixedPlace.run (fun _ => false) (false, false) 1) := by
  refine ⟨fun k p => ?_, fun k x y hxy => ?_, by decide, by decide⟩
  · cases k
    · by_cases hp : p = (false, true)
      · exact Or.inr (by simp [mixedPlace, mixedStep, hp])
      · exact Or.inl (by simp [mixedPlace, mixedStep, hp])
    · exact Or.inr (by simp [mixedPlace])
  · simp only [mixedPlace, id] at hxy ⊢
    rw [hxy]

/-- Control: a place whose only step is the knock meets way (a) but cannot rest, and two different held pairs
have one record profile (no committed record at all): the record-null layer at one place. -/
theorem control_without_a_rest_two_held_pairs_share_one_record_profile :
    OccupantSteps knockOnlyPlace ∧ ¬ knockOnlyPlace.CanRest ∧
    knockOnlyPlace.out (true, false) ≠ knockOnlyPlace.out (false, false) ∧
    knockOnlyPlace.recordProfile (true, false) = knockOnlyPlace.recordProfile (false, false) := by
  have hnr : ∀ (p : Bool × Bool) (σ : Nat → Unit) (t : Nat), ¬ knockOnlyPlace.RestsAt σ p t := by
    intro p σ t h
    exact knock_ne_self _ h
  refine ⟨occupantSteps_of_rest_or_reentry _ (fun _ => Or.inr (fun _ => rfl)), ?_, by decide, ?_⟩
  · rintro ⟨k, hk⟩
    exact knock_ne_self _ (hk (false, false))
  · funext σ t i
    apply propext
    constructor
    · rintro ⟨h, -⟩
      exact absurd h (hnr _ σ t)
    · rintro ⟨h, -⟩
      exact absurd h (hnr _ σ t)

end APFClosedWorld.Occupant

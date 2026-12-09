/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-06; not gated, not reviewed)
name: APFClosedWorld_at_a_held_place_under_B01_and_calls_38_40_42_the_physical_states_are_the_four_pairs_and_every_physical_fact_is_a_form_in_the_two_outputs_the_algebra_decides
title: At a held place, under B01 and calls 38, 40 and 42, the physical states are the four pairs of its two
 outputs, every physical fact is a form in the two outputs, and the primary algebra decides them. Phase D's
 target at one place, with a control for each call
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Record 127 (2026-12-06 16:15): calls 38 (yes), 40 (yes, for phase D only) and 42 (yes,
 as a reading). The restructure plan of 13:24, phase D; Sib's MSG 205 and 206 (one statement over one world that
 has both readings and holds; "every difference at a place is decided by readings of its outputs at some step").
 Record 122 and row 454 (a hold is a run of knocks). B01 as typed (Def_APF_B01_DeclaredInput). The Paper 5
 Supplement v7.33, lines 1433 to 1449 (the held-or-recorded dichotomy), as the statement aimed at. Rows 462 and
 463 (the algebra's completeness; Sib's bridge, for eval_congr).
status: PROVED in a supplied world (HeldPlace). Not matched at a second seat.
statement: in words.
 1. The outputs t steps on are the pair knocked t times; two states have one continuation profile (call 42)
    exactly when their outputs read alike now.
 2. Any pair is any other knocked some number of times; at a held place with a state, every combination of the
    two outputs is held; a held place's outputs never rest.
 3. The physical states (B01's quotient) are exactly the four pairs; a fact descends exactly when it is read
    from the pair.
 4. Every way of reading the pair is a form in variables 0 and 1 (formOf); the primary algebra decides every
    equality of readings of such forms at the place; under B01 every physical fact is such a form.
 5. The first output one step on is the second turned over; the first output read at two steps tells the place.
 6. closed_world_at_a_held_place: 3, 4 and B01 together.
 7. Controls. Call 40: a third component no output reads is not a physical fact, and B01 fails if it is taken as
    one. Call 42: the same hidden place passes B01 when the facts are only the readings, so it is B01 over every
    physical fact that excludes the third kind. Call 38: where the outputs never move, the first output and the
    blank read alike everywhere yet are not equal in the algebra.
note: What is proved is at one held place, whose step is the knock on two outputs. Rests, kept records (the
 recorded side of the dichotomy), many places, cost, the sum and space are not in the world. "No third kind"
 rests on B01 over every physical fact and on calls 40 and 42; it is not derived from the form alone (controls
 40 and 42). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFClosedWorld_AHeldPlaceItsTwoOutputsMovedByTheKnockAndTheirReadingsAtEveryStepAsItsContinuationProfile
import Theorems.Thm_APFB02_under_call_38_every_combination_of_sides_held_is_exactly_what_makes_the_primary_algebra_decide_every_equality_of_readings_at_the_states_Sibs_bridge

set_option autoImplicit false

namespace APFClosedWorld

open APFPaper5.K2.RunOfKnocks
open LawsOfForm

/-! ## 1. The knock moves the outputs; the readings at every step are read off the pair -/

/-- The outputs `t` steps on are the pair knocked `t` times. -/
theorem out_iterate {X : Type} (P : HeldPlace X) :
    ∀ (t : Nat) (x : X), P.out (P.step^[t] x) = knock^[t] (P.out x)
  | 0, _ => rfl
  | t + 1, x => by
      rw [Function.iterate_succ_apply, out_iterate P t (P.step x), P.step_is_knock,
        ← Function.iterate_succ_apply]

/-- Two states have one continuation profile (call 42's reading) exactly when their outputs read alike now. -/
theorem profile_eq_iff {X : Type} (P : HeldPlace X) (x y : X) :
    P.profile x = P.profile y ↔ P.out x = P.out y := by
  constructor
  · intro h
    have e1 : P.read 0 false y = P.read 0 false x :=
      cast (congrFun h (0, false, P.read 0 false x)) (show P.profile x (0, false, P.read 0 false x) from rfl)
    have e2 : P.read 0 true y = P.read 0 true x :=
      cast (congrFun h (0, true, P.read 0 true x)) (show P.profile x (0, true, P.read 0 true x) from rfl)
    simp only [HeldPlace.read, Function.iterate_zero, id] at e1 e2
    exact Prod.ext e1.symm e2.symm
  · intro h
    funext p
    simp only [HeldPlace.profile, HeldPlace.read, out_iterate, h]

/-! ## 2. Every pair is held: the four held values are one orbit of the knock -/

/-- Any pair is any other knocked some number of times. -/
theorem knock_orbit : ∀ q p : Bool × Bool, ∃ n : Nat, knock^[n] q = p := by
  rintro ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    first
    | exact ⟨0, rfl⟩
    | exact ⟨1, rfl⟩
    | exact ⟨2, rfl⟩
    | exact ⟨3, rfl⟩

/-- Every held value is the unmarked pair some number of knocks on: one waveform at four phases. -/
theorem every_pair_is_the_unmarked_pair_knocked (p : Bool × Bool) : ∃ n : Nat, knock^[n] (false, false) = p :=
  knock_orbit (false, false) p

/-- At a held place with a state, every combination of the two outputs' sides is held by some state:
B02's second sentence for the place's own two outputs follows from the hold. -/
theorem every_pair_held {X : Type} [Nonempty X] (P : HeldPlace X) : ∀ p : Bool × Bool, ∃ x : X, P.out x = p := by
  intro p
  obtain ⟨x0⟩ := ‹Nonempty X›
  obtain ⟨n, hn⟩ := knock_orbit (P.out x0) p
  exact ⟨P.step^[n] x0, by rw [out_iterate, hn]⟩

/-- A held place's outputs never rest: the knock fixes no pair. -/
theorem outputs_never_rest {X : Type} (P : HeldPlace X) (x : X) : P.out (P.step x) ≠ P.out x := by
  rw [P.step_is_knock]
  obtain ⟨a, b⟩ := P.out x
  cases a <;> cases b <;> simp [knock]

/-! ## 3. Under B01 read by call 42: the physical states are the four pairs, and the facts are read from the pair -/

/-- A held place's physical states (B01's quotient by continuation profile, call 42's reading) are the four
pairs of its two outputs, no more and no fewer. -/
theorem physical_states_are_the_four_pairs {X : Type} [Nonempty X] (P : HeldPlace X) :
    Nonempty (APFB01.PhysicalState P.profile ≃ Bool × Bool) := by
  classical
  have hc := every_pair_held P
  refine ⟨{ toFun := Quot.lift P.out (fun x y h => (profile_eq_iff P x y).1 h),
             invFun := fun p => APFB01.physicalClass P.profile (Classical.choose (hc p)),
             left_inv := ?_, right_inv := ?_ }⟩
  · intro s
    induction s using Quot.ind with
    | mk x =>
      show APFB01.physicalClass P.profile (Classical.choose (hc (P.out x))) = Quot.mk _ x
      exact Quot.sound ((profile_eq_iff P _ _).2 (Classical.choose_spec (hc (P.out x))))
  · intro p
    exact Classical.choose_spec (hc p)

/-- A fact descends to the physical states exactly when it is read from the pair of outputs. -/
theorem descends_iff_read_from_the_pair {X : Type} (P : HeldPlace X) (fact : X → Prop) :
    APFB01.Descends P.profile fact ↔ ∃ g : Bool × Bool → Prop, ∀ x : X, fact x ↔ g (P.out x) := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨fun p => ∃ y : X, P.out y = p ∧ fact y, fun x => ⟨fun hx => ⟨x, rfl, hx⟩, ?_⟩⟩
    rintro ⟨y, hy, hfy⟩
    have hcl : APFB01.physicalClass P.profile y = APFB01.physicalClass P.profile x :=
      Quot.sound ((profile_eq_iff P y x).2 hy)
    have := (hd y).1 hfy
    rw [hcl] at this
    exact (hd x).2 this
  · rintro ⟨g, hg⟩
    refine ⟨Quot.lift (fun x => g (P.out x)) (fun x y h => by rw [(profile_eq_iff P x y).1 h]), fun x => ?_⟩
    exact hg x

/-! ## 4. Call 38: every way of reading the pair is a form, and the algebra decides the forms -/

theorem eval_formOf (g : Bool × Bool → Bool) (p : Bool × Bool) : eval (outVal p) (formOf g) = g p := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;>
  cases h1 : g (false, false) <;> cases h2 : g (false, true) <;>
  cases h3 : g (true, false) <;> cases h4 : g (true, true) <;>
  simp [formOf, sel, minterm, lit, eval, outVal, h1, h2, h3, h4]

theorem freeVars_lit (n : Nat) (b : Bool) : freeVars (lit n b) = {n} := by
  cases b <;> simp [lit, freeVars]

theorem freeVars_formOf (g : Bool × Bool → Bool) : ∀ v ∈ freeVars (formOf g), v = 0 ∨ v = 1 := by
  have hm : ∀ (p : Bool × Bool) (v : Nat), v ∈ freeVars (minterm p) → v = 0 ∨ v = 1 := by
    intro p v hv
    simp only [minterm, freeVars, freeVars_lit, Finset.mem_union, Finset.mem_singleton] at hv
    exact hv
  have hs : ∀ (b : Bool) (e : Expr) (v : Nat), v ∈ freeVars (sel b e) → v ∈ freeVars e := by
    intro b e v hv
    cases b <;> simp_all [sel, freeVars]
  intro v hv
  simp only [formOf, freeVars, Finset.mem_union] at hv
  rcases hv with ((h | h) | (h | h)) <;> exact hm _ v (hs _ _ v h)

/-- At a held place, the primary algebra decides every equality of readings of forms in the two outputs. -/
theorem the_algebra_decides_the_readings_of_the_two_outputs {X : Type} [Nonempty X] (P : HeldPlace X)
    (a b : Expr) (ha : ∀ v ∈ freeVars a, v = 0 ∨ v = 1) (hb : ∀ v ∈ freeVars b, v = 0 ∨ v = 1) :
    Algebra a b ↔ ∀ x : X, eval (outVal (P.out x)) a = eval (outVal (P.out x)) b := by
  rw [LawsOfForm.algebraic_completeness]
  constructor
  · intro hv x
    exact hv _
  · intro hs ρ
    obtain ⟨x, hx⟩ := every_pair_held P (ρ 0, ρ 1)
    have key : ∀ e : Expr, (∀ v ∈ freeVars e, v = 0 ∨ v = 1) → eval ρ e = eval (outVal (P.out x)) e :=
      fun e he => APFB02.UnderCall38.eval_congr ρ _ e (fun v hv => by
        rcases he v hv with rfl | rfl <;> simp [outVal, hx])
    rw [key a ha, key b hb]
    exact hs x

/-- Under B01 (every physical fact descends), every physical fact of a held place is the reading of a form of
the primary algebra in its two outputs. -/
theorem under_B01_every_physical_fact_is_a_form_in_the_two_outputs {X : Type} (P : HeldPlace X)
    {PhysicalFact ReadoutFact ResultFact AdmissionFact : Type}
    (truth : PhysicalFact → X → Prop) (readoutTruth : ReadoutFact → X → Prop)
    (resultTruth : ResultFact → X → Prop) (admissionTruth : AdmissionFact → X → Prop)
    (hB01 : APF_B01_DeclaredInput P.profile truth readoutTruth resultTruth admissionTruth)
    (f : PhysicalFact) :
    ∃ e : Expr, (∀ v ∈ freeVars e, v = 0 ∨ v = 1) ∧ ∀ x : X, truth f x ↔ eval (outVal (P.out x)) e = true := by
  classical
  obtain ⟨g, hg⟩ := (descends_iff_read_from_the_pair P (truth f)).1 (hB01.1 f)
  refine ⟨formOf (fun p => decide (g p)), freeVars_formOf _, fun x => ?_⟩
  rw [eval_formOf, hg x]
  simp

/-! ## 5. One output over time reads the place -/

/-- The first output one step on is the second turned over: the pair is one waveform read at two phases. -/
theorem first_output_one_step_on_is_the_second_crossed {X : Type} (P : HeldPlace X) (x : X) :
    (P.out (P.step x)).1 = !(P.out x).2 := by
  rw [P.step_is_knock]
  rfl

/-- The first output, read at two steps, tells the whole place. -/
theorem the_first_output_over_two_steps_reads_the_place {X : Type} (P : HeldPlace X) (x y : X)
    (h0 : P.read 0 false x = P.read 0 false y) (h1 : P.read 1 false x = P.read 1 false y) :
    P.out x = P.out y := by
  simp only [HeldPlace.read, Function.iterate_zero, id, Function.iterate_one] at h0 h1
  rw [first_output_one_step_on_is_the_second_crossed, first_output_one_step_on_is_the_second_crossed] at h1
  exact Prod.ext (by simpa using h0) (by simpa using h1)

/-! ## 6. The target at one place -/

/-- **Closed-world completeness at a held place**, under B01 (call 42's reading of its profile), call 38 and
call 40 (the place's marks are its two outputs): the physical states are exactly the four pairs; every physical
fact is the reading of a form in the two outputs; and the primary algebra decides every equality of such
readings. -/
theorem closed_world_at_a_held_place {X : Type} [Nonempty X] (P : HeldPlace X)
    {PhysicalFact ReadoutFact ResultFact AdmissionFact : Type}
    (truth : PhysicalFact → X → Prop) (readoutTruth : ReadoutFact → X → Prop)
    (resultTruth : ResultFact → X → Prop) (admissionTruth : AdmissionFact → X → Prop)
    (hB01 : APF_B01_DeclaredInput P.profile truth readoutTruth resultTruth admissionTruth) :
    Nonempty (APFB01.PhysicalState P.profile ≃ Bool × Bool) ∧
    (∀ f : PhysicalFact, ∃ e : Expr, (∀ v ∈ freeVars e, v = 0 ∨ v = 1) ∧
        ∀ x : X, truth f x ↔ eval (outVal (P.out x)) e = true) ∧
    (∀ a b : Expr, (∀ v ∈ freeVars a, v = 0 ∨ v = 1) → (∀ v ∈ freeVars b, v = 0 ∨ v = 1) →
        (Algebra a b ↔ ∀ x : X, eval (outVal (P.out x)) a = eval (outVal (P.out x)) b)) :=
  ⟨physical_states_are_the_four_pairs P,
   under_B01_every_physical_fact_is_a_form_in_the_two_outputs P truth readoutTruth resultTruth admissionTruth hB01,
   fun a b ha hb => the_algebra_decides_the_readings_of_the_two_outputs P a b ha hb⟩

/-! ## 7. Controls -/

/-- Control for call 40: in a world whose states carry a third component no output reads, that component is not
a physical fact under B01 read by call 42. -/
theorem control_call_40_a_hidden_component_does_not_descend :
    ¬ APFB01.Descends hiddenPlace.profile (fun x => x.1 = true) := by
  rintro ⟨d, hd⟩
  have hx := (hd (true, (false, false))).1 rfl
  have hcl : APFB01.physicalClass hiddenPlace.profile (true, (false, false)) =
      APFB01.physicalClass hiddenPlace.profile (false, (false, false)) :=
    Quot.sound ((profile_eq_iff hiddenPlace _ _).2 rfl)
  rw [hcl] at hx
  have := (hd (false, (false, false))).2 hx
  exact Bool.false_ne_true this

/-- Control for call 40, as B01: with the hidden component among the physical facts, B01 fails at the hidden
place. So a third kind is excluded only by B01 over every physical fact together with a profile that reads
the two outputs alone. -/
theorem control_call_40_B01_fails_with_a_hidden_component
    {ReadoutFact ResultFact AdmissionFact : Type}
    (readoutTruth : ReadoutFact → Bool × (Bool × Bool) → Prop)
    (resultTruth : ResultFact → Bool × (Bool × Bool) → Prop)
    (admissionTruth : AdmissionFact → Bool × (Bool × Bool) → Prop) :
    ¬ APF_B01_DeclaredInput hiddenPlace.profile (fun (_ : Unit) (x : Bool × (Bool × Bool)) => x.1 = true)
        readoutTruth resultTruth admissionTruth := fun h =>
  control_call_40_a_hidden_component_does_not_descend (h.1 ())

/-- Control for call 42: the same hidden place meets B01 when the fact family is only the readings. So what
excludes the third kind is B01 taken over every physical fact (closure, call 42), not the readings. -/
theorem control_call_42_a_selected_family_lets_the_hidden_place_through :
    APF_B01_DeclaredInput hiddenPlace.profile
      (fun (p : Nat × Bool × Bool) (x : Bool × (Bool × Bool)) => hiddenPlace.profile x p)
      (fun (e : Empty) _ => e.elim) (fun (e : Empty) _ => e.elim) (fun (e : Empty) _ => e.elim) := by
  refine ⟨fun p => ⟨Quot.lift (fun x => hiddenPlace.profile x p) (fun x y h => congrFun h p), fun x => Iff.rfl⟩,
    fun e => e.elim, fun e => e.elim, fun e => e.elim⟩

/-- Control for call 38: where the two outputs never move, the readings do not decide the algebra: the first
output and the blank read alike at every state, yet they are not equal in the primary algebra. -/
theorem control_call_38_outputs_that_never_move {X : Type} (out : X → Bool × Bool)
    (hrest : ∀ x : X, out x = (false, false)) :
    (∀ x : X, eval (outVal (out x)) (Expr.var 0) = eval (outVal (out x)) Expr.blank) ∧
    ¬ Algebra (Expr.var 0) Expr.blank := by
  refine ⟨fun x => by simp [eval, outVal, hrest x], fun h => ?_⟩
  have := (LawsOfForm.algebraic_completeness _ _).1 h (fun _ => true)
  simp [eval] at this

end APFClosedWorld

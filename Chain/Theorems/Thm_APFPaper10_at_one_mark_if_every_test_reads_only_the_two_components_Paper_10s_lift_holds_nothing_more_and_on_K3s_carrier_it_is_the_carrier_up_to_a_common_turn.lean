/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-04; not gated, not reviewed; first built beside the tree, carried into it by pass 365 with only its imports and this line changed)
name: APFPaper10_at_one_mark_if_every_test_reads_only_the_two_components_Paper_10s_lift_holds_nothing_more_and_on_K3s_carrier_it_is_the_carrier_up_to_a_common_turn
title: At one mark, if every test reads only the two components, Paper 10's lift holds nothing more than they do; and on K3's carrier, under the continuation profile, the lift is the carrier up to a common turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 4 December, 09:28 Pacific: "Yes", to this seat's question:
 "Should I fold that into step 2 (building Paper 10 beside the tree) and try to type 'nothing more at one mark'
 from its lift theorem, along with step 1?" A direction; not a ruling. The author's ruling of 19 November
 06:53 HST, as recorded by the pull-back seat: "At one mark, two ways that keep no record hold their two
 profiles and one sign between them, and nothing more", with its record's reading 1: "At one mark, Paper 10's
 lift is W_A and that sign", and the tee-up's line that Paper 10's lift is "the germs taken up to what any
 admitted test tells apart" (Paper 10 v1.26, 252 and 287 to 290). Paper 10's Prove2Me files, read from the
 author's computer at __APF Library/Prove2Me/Paper10 on 4 December: Definitions/Def_APFPaper10_HeldQuotients.lean
 (operationalSetoid, Complete, projection) and HeldQuotientsProofs.lean (Paper 10 XIII, "Operational Quotients
 and Complete Held Representations": observed_equivalence, quotient_factorization), built here unchanged beside
 the tree. K3: Thm_APFPaper5_K3_two_components (commonTurn_unseen, cross_invariant_under_commonTurn,
 same_records_give_common_turn) and Thm_APFPaper5_K3_unseen_dichotomy (records_of_plainAfterTurn_eq,
 plainAfterTurn_eq_of_records), 13 November.
status: Theorems. Statements 1 and 2 are said of any space of what is held and any tests. Statements 3 to 5
 are said on K3's two components read in values and rates, with K3's continuation profile plainAfterTurn as
 the tests. The hypothesis that carries the weight is named: every test at the mark reads only the two
 components. That is a reading. It is the carrier gap put as a statement about tests, and it is NOT shown
 here or anywhere on file. Nothing is derived from the six inputs.
statement: in words.
 1. If every test reads what is held only through some map, then two things that map alike are not told
    apart; Paper 10's lift is then the image of a unique map from the classes of that map, and that map is
    onto: the lift holds nothing more than the map does.
 2. So a third datum that no test reads is null in the lift: what is held with it and without it is one.
 3. On K3's two components, under the continuation profile, where the first component costs something, two
    held states are told apart exactly when no common turn carries one to the other: the lift is the carrier
    up to a common turn.
 4. Neither component is null in that lift: a held state whose second component is not nought is told apart
    from the same state with that component taken away, and likewise for the first.
 5. Together: if the tests at one mark are the continuation profile of the two components and nothing else,
    then whatever else is held beside them, two held things are one in the lift exactly when a common turn
    carries the one's two components to the other's. Nothing more is held.
not shown: that the tests at a mark read only two components (the carrier gap); that the two components are a
 mark's two sides; the ruling's "one sign", which in the whole-number world of pass 140 is what is left of the
 relative turn when numbers lie on lines; the case where the first component costs nothing (the same holds by
 the same proof with the second component, not typed here).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper10_HeldQuotientsOfPaper10WithItsFactorMapMadePublic
import Theorems.Thm_APFPaper10_Paper_10s_held_quotients_carried_into_the_tree_the_observed_equivalence_the_factorization_through_the_quotient_completeness_and_two_boundaries
import Theorems.Thm_APFPaper5_K3_two_components
import Theorems.Thm_APFPaper5_K3_unseen_dichotomy

set_option autoImplicit false

namespace APFPaper10.NothingMoreAtOneMark

open APFPaper10.HeldQuotients APFPaper5.K3

/-- 1. If every test reads what is held only through a map, the lift holds nothing more than the map does. -/
theorem if_every_test_reads_only_through_a_map_the_lift_holds_nothing_more_than_it
    {X Y T R : Type*} (observe : X → T → R) (arms : X → Y) (read : Y → T → R)
    (h : ∀ (x : X) (t : T), observe x t = read (arms x) t) :
    (∀ x y : X, arms x = arms y → (operationalSetoid observe).r x y) ∧
    (∃! f : Quotient (Setoid.ker arms) → Quotient (operationalSetoid observe),
      projection (operationalSetoid observe) = f ∘ projection (Setoid.ker arms)) ∧
    (∀ f : Quotient (Setoid.ker arms) → Quotient (operationalSetoid observe),
      projection (operationalSetoid observe) = f ∘ projection (Setoid.ker arms) → Function.Surjective f) := by
  have h1 : ∀ x y : X, arms x = arms y → (operationalSetoid observe).r x y := by
    intro x y hxy
    exact (observed_equivalence observe x y).mpr (fun t => by rw [h, h, hxy])
  refine ⟨h1, quotient_factorization (Setoid.ker arms) (projection (operationalSetoid observe))
    (fun x y hxy => Quotient.sound (h1 x y hxy)), ?_⟩
  intro f hf q
  induction q using Quotient.inductionOn with
  | h x => exact ⟨projection (Setoid.ker arms) x, (congrFun hf x).symm⟩

/-- 2. A third datum that no test reads is null in the lift. -/
theorem a_third_datum_that_no_test_reads_is_null_in_the_lift {Y E T R : Type*} (read : Y → T → R)
    (y : Y) (e e' : E) :
    (operationalSetoid (fun p : Y × E => read p.1)).r (y, e) (y, e') :=
  (if_every_test_reads_only_through_a_map_the_lift_holds_nothing_more_than_it
    (fun p : Y × E => read p.1) Prod.fst read (fun _ _ => rfl)).1 (y, e) (y, e') rfl

/-- 3. On K3's two components, under the continuation profile, the lift is the carrier up to a common turn. -/
theorem under_the_continuation_profile_the_lift_is_the_carrier_up_to_a_common_turn (h h' : Held2)
    (hA : recA h ≠ 0) :
    (operationalSetoid plainAfterTurn).r h h' ↔ ∃ c s : ℝ, c * c + s * s = 1 ∧ commonTurn c s h = h' := by
  constructor
  · intro hr
    have hp : plainAfterTurn h = plainAfterTurn h' :=
      funext ((observed_equivalence plainAfterTurn h h').mp hr)
    obtain ⟨e1, _, e3, e4⟩ := records_of_plainAfterTurn_eq h h' hp
    exact same_records_give_common_turn h h' hA e1.symm e3.symm e4.symm
  · rintro ⟨c, s, hcs, rfl⟩
    obtain ⟨e1, e2, _, _⟩ := commonTurn_unseen c s hcs h
    obtain ⟨e3, e4⟩ := cross_invariant_under_commonTurn c s hcs h
    have hp : plainAfterTurn h = plainAfterTurn (commonTurn c s h) :=
      plainAfterTurn_eq_of_records h _ e1.symm e2.symm e3.symm e4.symm
    exact (observed_equivalence plainAfterTurn h _).mpr (fun t => congrFun hp t)

/-- 4. Neither component is null in that lift. -/
theorem neither_component_is_null_in_the_lift (h : Held2) :
    (recB h ≠ 0 → ¬ (operationalSetoid plainAfterTurn).r h ⟨h.a1, h.a2, 0, 0⟩) ∧
    (recA h ≠ 0 → ¬ (operationalSetoid plainAfterTurn).r h ⟨0, 0, h.b1, h.b2⟩) := by
  constructor
  · intro hB hr
    have hp : plainAfterTurn h = plainAfterTurn ⟨h.a1, h.a2, 0, 0⟩ :=
      funext ((observed_equivalence plainAfterTurn _ _).mp hr)
    obtain ⟨_, e2, _, _⟩ := records_of_plainAfterTurn_eq _ _ hp
    apply hB
    rw [e2]
    simp [recB]
  · intro hA hr
    have hp : plainAfterTurn h = plainAfterTurn ⟨0, 0, h.b1, h.b2⟩ :=
      funext ((observed_equivalence plainAfterTurn _ _).mp hr)
    obtain ⟨e1, _, _, _⟩ := records_of_plainAfterTurn_eq _ _ hp
    apply hA
    rw [e1]
    simp [recA]

/-- 5. Together: if the tests at one mark are the continuation profile of the two components and nothing else,
two held things are one in the lift exactly when a common turn carries the one's two components to the
other's, whatever else is held beside them. -/
theorem if_the_tests_at_one_mark_read_only_the_two_components_nothing_more_is_held {E : Type*}
    (h h' : Held2) (e e' : E) (hA : recA h ≠ 0) :
    (operationalSetoid (fun p : Held2 × E => plainAfterTurn p.1)).r (h, e) (h', e') ↔
      ∃ c s : ℝ, c * c + s * s = 1 ∧ commonTurn c s h = h' := by
  rw [← under_the_continuation_profile_the_lift_is_the_carrier_up_to_a_common_turn h h' hA,
    observed_equivalence, observed_equivalence]

end APFPaper10.NothingMoreAtOneMark

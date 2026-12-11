/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-04; not gated, not reviewed; first built beside the tree, carried into it by pass 365 with only its imports and this line changed)
name: APFPaper10_where_what_is_read_now_fixes_every_later_count_and_every_continuation_is_read_through_later_counts_the_tests_now_are_complete_and_the_lift_holds_nothing_more
title: Where what a count reads now fixes every later count, and every admissible continuation is read through later counts, the counts now are all the tests: B01's object is what they read, and on K3's carrier the lift holds the two components up to a common turn and nothing more
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 4 December, 09:54 Pacific: "yes", to this seat's question:
 "Want me to type that, with the 'every continuation is read by counts' step named as the remaining
 reading?" A direction; not a ruling. Sib's ANSWER_and_RECEIPT of 09:48: the tests at a mark are named on
 file since 19 November (readings of the profile and the meeting of two ways), and their completeness, "and
 nothing more", is a premise. Rulings used, as recorded by this seat on 20 November: 14:11 HST, "what a count
 reads of a way now fixes everything a later count will read of it", read of one thing's ways only (his word
 of 14:21 HST), "later" meaning after the ways are carried on by steps that keep no record, and NOT covering
 makings; 14:04 HST, "a count" includes counts made later. B01 as installed at revision 2026-11-28.1, as Sib's
 page quotes it: "A physical object is its admissible continuation profile." Paper 10 XIII (operationalSetoid,
 observed_equivalence, quotient_factorization), built beside the tree. Row 348
 (APFPaper10.NothingMoreAtOneMark) for the lift on K3's carrier under the continuation profile. Pass 116
 (20 November), which typed the 14:11 sentence for two-part numbers: two collections hold one number exactly
 when they count the same now.
status: Theorems on any space of what is held, any counts and any continuations, and on K3's two components.
 Taken as hypotheses, and named: (hnow) the 14:11 ruling, typed as: two things that count the same now count
 the same after every stretch of carrying on; (hR) THE REMAINING READING: every admissible continuation reads
 what is held only through the counts it gives after the stretches of carrying on; (hcont, for the converse
 only) a count now is one of the admissible continuations. B01 enters as the lift itself: a physical object is
 the class of what is held under its continuation profile, Paper 10's operational quotient. Nothing is
 derived from the six inputs. hR is not ruled, and the 14:11 record says it is not a ruling on makings.
statement: in words.
 1. With hnow and hR, two things that count the same now are one object in B01's sense: the counts now are
    complete.
 2. With hcont as well, two things are one object exactly when they count the same now.
 3. With hnow and hR, B01's objects are the image of a unique map from the classes of the counts now, and that
    map is onto: the objects hold nothing more than the counts now read.
 4. Control, hnow load-bearing: a world in which a later count reads what no count reads now. hR holds, hnow
    fails (typed), and two things that count the same now are two objects.
 5. Control, hR load-bearing: a world in which every count is the same now and later, so hnow holds, and one
    making reads what no count does. Two things that count the same now are two objects.
 6. On K3's two components, with a third datum of any kind beside them: if the counts now are K3's
    continuation profile and nothing else, then under hnow, hR and hcont two held things are one object exactly
    when a common turn carries the one's two components to the other's (where the first component costs
    something). The third datum is not held.
what moves: the three "and nothing more" rulings of 19 November 06:53 and 13:31 and 20 November 13:52 HST are
 not used. Their content for one thing's ways at a mark follows from the 14:11 ruling, B01 and hR.
not shown: hR, above all for makings; that the counts now at a mark are K3's continuation profile (the list of
 19 November, read on K3's carrier); anything about two tied things, which the 14:11 ruling does not cover;
 that the two components are a mark's two sides. The carrier gap is not narrowed: it is restated as hR with
 the list.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper10_HeldQuotientsOfPaper10WithItsFactorMapMadePublic
import Theorems.Thm_APFPaper10_Paper_10s_held_quotients_carried_into_the_tree_the_observed_equivalence_the_factorization_through_the_quotient_completeness_and_two_boundaries
import Theorems.Thm_APFPaper10_at_one_mark_if_every_test_reads_only_the_two_components_Paper_10s_lift_holds_nothing_more_and_on_K3s_carrier_it_is_the_carrier_up_to_a_common_turn

set_option autoImplicit false

namespace APFPaper10.TheTestsNowAreComplete

open APFPaper10.HeldQuotients APFPaper5.K3

/-- 1. With the 14:11 ruling and the remaining reading, the counts now are complete. -/
theorem two_things_that_count_the_same_now_are_one_object
    {X K Z S C R : Type*} (count : X → K → Z) (go : S → X → X) (profile : X → C → R)
    (hnow : ∀ x y : X, (∀ k : K, count x k = count y k) → ∀ (t : S) (k : K), count (go t x) k = count (go t y) k)
    (hR : ∃ read : (S → K → Z) → C → R, ∀ x : X, profile x = read (fun t k => count (go t x) k))
    (x y : X) (hxy : ∀ k : K, count x k = count y k) :
    (operationalSetoid profile).r x y := by
  obtain ⟨read, hread⟩ := hR
  have htab : (fun t k => count (go t x) k) = (fun t k => count (go t y) k) :=
    funext fun t => funext fun k => hnow x y hxy t k
  apply (observed_equivalence profile x y).mpr
  intro c
  rw [hread x, hread y, htab]

/-- 2. With a count now among the continuations, two things are one object exactly when they count the same
now. -/
theorem one_object_exactly_when_they_count_the_same_now
    {X K Z S C R : Type*} (count : X → K → Z) (go : S → X → X) (profile : X → C → R)
    (hnow : ∀ x y : X, (∀ k : K, count x k = count y k) → ∀ (t : S) (k : K), count (go t x) k = count (go t y) k)
    (hR : ∃ read : (S → K → Z) → C → R, ∀ x : X, profile x = read (fun t k => count (go t x) k))
    (hcont : ∀ x y : X, (operationalSetoid profile).r x y → ∀ k : K, count x k = count y k)
    (x y : X) :
    (operationalSetoid profile).r x y ↔ ∀ k : K, count x k = count y k :=
  ⟨hcont x y, two_things_that_count_the_same_now_are_one_object count go profile hnow hR x y⟩

/-- 3. B01's objects hold nothing more than the counts now read. -/
theorem the_objects_hold_nothing_more_than_the_counts_now
    {X K Z S C R : Type*} (count : X → K → Z) (go : S → X → X) (profile : X → C → R)
    (hnow : ∀ x y : X, (∀ k : K, count x k = count y k) → ∀ (t : S) (k : K), count (go t x) k = count (go t y) k)
    (hR : ∃ read : (S → K → Z) → C → R, ∀ x : X, profile x = read (fun t k => count (go t x) k)) :
    (∃! f : Quotient (Setoid.ker count) → Quotient (operationalSetoid profile),
      projection (operationalSetoid profile) = f ∘ projection (Setoid.ker count)) ∧
    (∀ f : Quotient (Setoid.ker count) → Quotient (operationalSetoid profile),
      projection (operationalSetoid profile) = f ∘ projection (Setoid.ker count) → Function.Surjective f) := by
  refine ⟨quotient_factorization (Setoid.ker count) (projection (operationalSetoid profile))
    (fun x y hxy => Quotient.sound (two_things_that_count_the_same_now_are_one_object count go profile hnow hR
      x y (fun k => congrFun hxy k))), ?_⟩
  intro f hf q
  induction q using Quotient.inductionOn with
  | h x => exact ⟨projection (Setoid.ker count) x, (congrFun hf x).symm⟩

/-- 4. Control, the 14:11 ruling is load-bearing: a later count reads what no count reads now. -/
theorem a_control_where_a_later_count_reads_what_no_count_reads_now :
    (∃ read : (Bool → Unit → Bool) → (Bool × Unit) → Bool, ∀ x : Bool × Bool,
      (fun (p : Bool × Bool) (c : Bool × Unit) =>
        ((fun (t : Bool) (q : Bool × Bool) => if t then (q.2, q.1) else q) c.1 p).1) x =
      read (fun t _ => ((fun (t : Bool) (q : Bool × Bool) => if t then (q.2, q.1) else q) t x).1)) ∧
    (∀ k : Unit, (fun (p : Bool × Bool) (_ : Unit) => p.1) (false, false) k =
      (fun (p : Bool × Bool) (_ : Unit) => p.1) (false, true) k) ∧
    ¬ (operationalSetoid (fun (p : Bool × Bool) (c : Bool × Unit) =>
        ((fun (t : Bool) (q : Bool × Bool) => if t then (q.2, q.1) else q) c.1 p).1)).r (false, false) (false, true) ∧
    ¬ (∀ x y : Bool × Bool, (∀ k : Unit, (fun (p : Bool × Bool) (_ : Unit) => p.1) x k =
        (fun (p : Bool × Bool) (_ : Unit) => p.1) y k) →
      ∀ (t : Bool) (k : Unit),
        (fun (p : Bool × Bool) (_ : Unit) => p.1) ((fun (t : Bool) (q : Bool × Bool) => if t then (q.2, q.1) else q) t x) k =
        (fun (p : Bool × Bool) (_ : Unit) => p.1) ((fun (t : Bool) (q : Bool × Bool) => if t then (q.2, q.1) else q) t y) k) := by
  refine ⟨⟨fun tab c => tab c.1 c.2, fun x => rfl⟩, fun _ => rfl, ?_, ?_⟩
  · intro h
    have e := (observed_equivalence _ _ _).mp h (true, ())
    simp at e
  · intro h
    have e := h (false, false) (false, true) (fun _ => rfl) true ()
    simp at e

/-- 5. Control, the remaining reading is load-bearing: every count is the same now and later, and one making
reads what no count does. -/
theorem a_control_where_a_making_reads_what_no_count_does :
    (∀ x y : Bool, (∀ k : Unit, (fun (_ : Bool) (_ : Unit) => ()) x k = (fun (_ : Bool) (_ : Unit) => ()) y k) →
      ∀ (t : Unit) (k : Unit), (fun (_ : Bool) (_ : Unit) => ()) ((fun (_ : Unit) (q : Bool) => q) t x) k =
        (fun (_ : Bool) (_ : Unit) => ()) ((fun (_ : Unit) (q : Bool) => q) t y) k) ∧
    ¬ (operationalSetoid (fun (p : Bool) (_ : Unit) => p)).r false true := by
  refine ⟨fun _ _ _ _ _ => rfl, ?_⟩
  intro h
  have e := (observed_equivalence _ _ _).mp h ()
  simp at e

/-- 6. On K3's two components with a third datum beside them: if the counts now are K3's continuation profile
and nothing else, then under the 14:11 ruling, the remaining reading and a count now being a continuation, two
held things are one object exactly when a common turn carries the one's two components to the other's. -/
theorem on_K3s_carrier_the_objects_are_the_two_components_up_to_a_common_turn_and_nothing_more
    {E S C R : Type*} (go : S → Held2 × E → Held2 × E) (profile : Held2 × E → C → R)
    (hnow : ∀ x y : Held2 × E, (∀ k, plainAfterTurn x.1 k = plainAfterTurn y.1 k) →
      ∀ (t : S) k, plainAfterTurn (go t x).1 k = plainAfterTurn (go t y).1 k)
    (hR : ∃ read : (S → (ℝ × ℝ × (ℝ × ℝ × ℝ)) → Prop) → C → R,
      ∀ x : Held2 × E, profile x = read (fun t k => plainAfterTurn (go t x).1 k))
    (hcont : ∀ x y : Held2 × E, (operationalSetoid profile).r x y → ∀ k, plainAfterTurn x.1 k = plainAfterTurn y.1 k)
    (h h' : Held2) (e e' : E) (hA : recA h ≠ 0) :
    (operationalSetoid profile).r (h, e) (h', e') ↔ ∃ c s : ℝ, c * c + s * s = 1 ∧ commonTurn c s h = h' := by
  rw [one_object_exactly_when_they_count_the_same_now (fun p k => plainAfterTurn p.1 k) go profile hnow hR hcont,
    ← APFPaper10.NothingMoreAtOneMark.under_the_continuation_profile_the_lift_is_the_carrier_up_to_a_common_turn h h' hA,
    observed_equivalence]

end APFPaper10.TheTestsNowAreComplete

/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_call_7_at_the_ends_is_one_profile_for_one_oriented_multiplicity_which_is_the_raw_forms_law_and_B01_with_the_oriented_multiplicity_sentence_does_not_give_it
title: Call 7 at the ends is one continuation profile for one oriented multiplicity, which is the raw form's law;
 B01 with the oriented-multiplicity sentence does not give it
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 20:14 ("Proceed"), a direction, not a ruling; Auditor 150 and the builder's
 358 put call 7's test with this seat. Call 7 (record 109): "B01, read for records: two objects no record tells
 apart are one." At the ends of BASIS 57 it grounds hB01 (records that agree give one object), beside hrec or hOM
 (the installed oriented-multiplicity sentence: a record of a family that keeps no record of its members reads it
 only through oriented multiplicity). B01: an object is its admissible continuation profile (the master's
 APFB01.PhysicalState; OnTheOriginal.Obj). Used: the master's Drawing and omult; this packet's pairDrawing, RawEq
 and IsSheet and its theorems 2, 3 and 7.
status: PROVED (standard axioms). No definitions.
statement: in words. Families (or runs of hops) F have drawings dr F and continuation profiles prof F; B01 takes
 the object to be the profile. ρ are records.
 1. Call 7 said of B01's objects, with the oriented-multiplicity sentence for the records, gives one profile to
    families of one oriented multiplicity (written D-OM below).
 2. Where the records read exactly the oriented multiplicity, D-OM gives call 7 said of B01's objects.
 3. D-OM gives the ends at one drawing and at one oriented multiplicity for B01's objects, with no record premise
    and no call 7.
 4. B01 and the oriented-multiplicity sentence do not give call 7: a family drawn empty and a family of a mark
    beside its twin have one oriented multiplicity, every record reads them alike, and a continuation tells them
    apart.
 5-6. The raw form's law gives D-OM: where a family's profile depends only on its drawing's raw form, families of
    one oriented multiplicity have one profile (finitely many marks, a sheet of the twin; or a twin that moves
    every mark on ordered marks).
 7. Conversely D-OM is the raw form's law: profiles that agree on one oriented multiplicity agree on raw-equal
    drawings.
note: What it shows. At the one-drawing end and at K3 at a place, call 7 carries exactly D-OM: with the sentence it
 gives D-OM (1), and D-OM does its work with no call 7 (3); where records read exactly oriented multiplicity the
 two are one (2). D-OM is not B01 and the sentence (4); it is the raw form's law, that a family which keeps no
 record of its members continues as its raw form (5-7). Read with runs of hops for families and the run's drawing
 for dr, 1 says the same of the grid end: call 7 there carries D-OM on runs. So call 7 can leave the ends only with
 the raw form's law, derived or adopted. Not shown: that law, on the original occupant or anywhere; that call 7 at
 the record form is anything but what a kept record is. Record 149 (keep call 7; test D-OM) is unchanged. No lane.
 No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_oriented_multiplicity_is_the_raw_forms_own_reading_where_a_mark_beside_its_twin_is_nothing_given_a_twin_that_moves_every_mark_and_on_E4_the_twin_crosses_both_outputs

set_option autoImplicit false

namespace APFSib.MobiusOccupant.CallSeven

open APFOriented APFSib.MobiusOccupant

variable {X : Type*} {Fam ι Q : Type*}

/-- 1. Call 7 said of B01's objects (records that agree give one continuation profile), with the
oriented-multiplicity sentence for those records, gives one profile to families of one oriented multiplicity. -/
theorem call_7_with_the_oriented_multiplicity_sentence_gives_one_profile_to_one_oriented_multiplicity
    (tw : X → X) (dr : Fam → Drawing X) (prof : Fam → Q → Prop) (ρ : ι → Fam → Bool)
    (hB01 : ∀ F F', (∀ k, ρ k F = ρ k F') → prof F = prof F')
    (hrec : ∀ k F F', omult tw (dr F) = omult tw (dr F') → ρ k F = ρ k F')
    (F F' : Fam) (h : omult tw (dr F) = omult tw (dr F')) : prof F = prof F' :=
  hB01 F F' fun k => hrec k F F' h

/-- 2. Conversely, where the records read exactly the oriented multiplicity (they agree only on families of one
oriented multiplicity), one profile for one oriented multiplicity gives call 7 said of B01's objects. -/
theorem one_profile_for_one_oriented_multiplicity_gives_call_7_where_records_read_exactly_it
    (tw : X → X) (dr : Fam → Drawing X) (prof : Fam → Q → Prop) (ρ : ι → Fam → Bool)
    (hexact : ∀ F F', (∀ k, ρ k F = ρ k F') → omult tw (dr F) = omult tw (dr F'))
    (hDOM : ∀ F F', omult tw (dr F) = omult tw (dr F') → prof F = prof F')
    (F F' : Fam) (h : ∀ k, ρ k F = ρ k F') : prof F = prof F' :=
  hDOM F F' (hexact F F' h)

/-- 3. One profile for one oriented multiplicity gives the end at one drawing, and at one oriented multiplicity,
for B01's objects, with no record premise and no call 7. -/
theorem one_profile_for_one_oriented_multiplicity_gives_the_ends_with_no_call_7
    (tw : X → X) (dr : Fam → Drawing X) (prof : Fam → Q → Prop)
    (hDOM : ∀ F F', omult tw (dr F) = omult tw (dr F') → prof F = prof F') (F F' : Fam) :
    (dr F = dr F' → prof F = prof F') ∧ (omult tw (dr F) = omult tw (dr F') → prof F = prof F') :=
  ⟨fun h => hDOM F F' (by rw [h]), hDOM F F'⟩

/-- 4. B01 and the oriented-multiplicity sentence do not give call 7: two families, one drawn empty and one a
mark beside its twin, have one oriented multiplicity and every record reads them alike, yet a continuation tells
them apart, so they are two objects. -/
theorem B01_and_the_oriented_multiplicity_sentence_do_not_give_call_7 :
    ∃ (dr : Bool → Drawing Bool) (prof : Bool → Unit → Prop) (ρ : Unit → Bool → Bool),
      (∀ k F F', omult not (dr F) = omult not (dr F') → ρ k F = ρ k F') ∧
      ¬ (∀ F F', (∀ k, ρ k F = ρ k F') → prof F = prof F') := by
  refine ⟨fun F => if F then pairDrawing not true else 0, fun F _ => F = true, fun _ _ => true,
    fun _ _ _ _ => rfl, fun h => ?_⟩
  have := congrFun (h true false fun _ => rfl) ()
  simp at this

/-- 5. The raw form's law gives one profile for one oriented multiplicity: where a family's continuation profile
depends only on its drawing's raw form (drawings one where they differ by marks beside their twins), families of
one oriented multiplicity have one profile, on finitely many marks with a sheet of the twin. -/
theorem where_continuations_read_only_the_raw_form_one_oriented_multiplicity_gives_one_profile
    [DecidableEq X] [Fintype X] (tw : X → X) (htw : ∀ x, tw (tw x) = x) (pos : X → Prop) [DecidablePred pos]
    (hs : IsSheet tw pos) (dr : Fam → Drawing X) (prof : Fam → Q → Prop)
    (hraw : ∀ F F', RawEq tw (dr F) (dr F') → prof F = prof F')
    (F F' : Fam) (h : omult tw (dr F) = omult tw (dr F')) : prof F = prof F' :=
  hraw F F' (drawings_of_one_oriented_multiplicity_are_raw_equal tw htw pos hs _ _ h)

/-- 6. The same with a twin that moves every mark, on finitely many ordered marks: the sheet comes from the twin. -/
theorem with_a_twin_that_moves_every_mark_the_raw_forms_law_gives_one_profile_for_one_oriented_multiplicity
    [DecidableEq X] [Fintype X] [LinearOrder X] (tw : X → X) (htw : ∀ x, tw (tw x) = x) (hfree : ∀ x, tw x ≠ x)
    (dr : Fam → Drawing X) (prof : Fam → Q → Prop)
    (hraw : ∀ F F', RawEq tw (dr F) (dr F') → prof F = prof F')
    (F F' : Fam) (h : omult tw (dr F) = omult tw (dr F')) : prof F = prof F' := by
  classical
  exact where_continuations_read_only_the_raw_form_one_oriented_multiplicity_gives_one_profile tw htw
    (fun x => x < tw x) (a_twin_that_moves_every_mark_has_a_sheet tw htw hfree) dr prof hraw F F' h

/-- 7. And conversely, one profile for one oriented multiplicity is the raw form's law: profiles that agree on
drawings of one oriented multiplicity agree on raw-equal drawings. -/
theorem one_profile_for_one_oriented_multiplicity_is_the_raw_forms_law [DecidableEq X]
    (tw : X → X) (htw : ∀ x, tw (tw x) = x) (dr : Fam → Drawing X) (prof : Fam → Q → Prop)
    (hDOM : ∀ F F', omult tw (dr F) = omult tw (dr F') → prof F = prof F')
    (F F' : Fam) (h : RawEq tw (dr F) (dr F')) : prof F = prof F' :=
  hDOM F F' (raw_equal_drawings_have_one_oriented_multiplicity tw htw _ _ h)

end APFSib.MobiusOccupant.CallSeven

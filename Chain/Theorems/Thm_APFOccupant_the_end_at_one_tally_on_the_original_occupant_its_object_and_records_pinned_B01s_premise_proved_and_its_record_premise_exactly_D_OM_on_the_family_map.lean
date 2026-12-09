/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_the_end_at_one_tally_on_the_original_occupant_its_object_and_records_pinned_B01s_premise_proved_and_its_record_premise_exactly_D_OM_on_the_family_map
title: The end at one tally on the original occupant: its object and records pinned, B01's premise proved, and its
 record premise exactly D-OM on the family map
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Auditor's 020 (D-OM, the right one-way target, with the original objects bound) and
 021 (the author's priority, relayed: "we need to tie the ends to the acual occupant per your 020 note"; the
 builder owns statement 13 and its binder table), confirmed to this seat by the author at 13:40 Pacific: "Yes,
 proceed. Let's get this on our tree." Imported: row 537 (the original object and its profile reading); row 528
 (statement 13, families_of_one_tally_are_one); Paper 1's Cont and Executes; B01's physicalClass.
status: PROVED. Statement 4 takes D-OM on the family map as a named hypothesis; it is not supplied.
statement: in words. Fix one original context g, its step relation, resource, calibration and capacity. Pin
 statement 13's object to the B01 class of a raw possibility of g, and its records to the readings of the original
 profile, word by word.
 1. B01's premise of statement 13 is a theorem: objects that every original word reads alike are one object.
 2. One profile exactly when one execution on in-budget words (the whole-word budget reads no state).
 3. Statement 13's record premise, so pinned, is exactly D-OM on the family map rep: families of one oriented
    multiplicity have one execution domain on in-budget words, from rep fam and rep fam'.
 4. The end at one tally on the original occupant: given D-OM on rep, families of one tally are one original
    object. It is statement 13 itself, with obj and its records pinned.
 5. The same, on a selected sector: D-OM asked only of the sector's families.
 6. The same, from raw possibilities to families (the Seeker's direction): with a family famOf for each raw
    possibility of a sector and D-OM through it, two raw possibilities whose families have one tally are one object.
note: What it changes. Statement 13 no longer quantifies over any object and any records: its object is the
 original B01 class, its records the original profile, its B01 premise proved. What is left is two exact items:
 (i) the family map rep : FamilyN n -> Raw g (or famOf : Raw g -> FamilyN n), not supplied; and (ii) D-OM on it,
 typed in statement 3, the Auditor's 020 target, not supplied. Equal tallies give equal oriented multiplicity, so
 D-OM is asked only where the end uses it. Guards kept: one context g (no transport across contexts); rep's values
 are admitted raw inputs of g, not the carrier (Paper 1 v9.27 line 1874); records here are the full profile, not
 B06's kept records. WHAT IT DOES NOT SHOW. The family map, or D-OM on it; a world showing D-OM is needed for a given
 map; the other ends (K3 at a place, the grid) on this binding; the reading of statement 13's records as B06's kept
 records, under which the B01 premise is open and the record premise is the basement's sentence. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheOriginalObjectOfARawPossibilityItsB01ClassAndTheReadingOfEachOriginalWordOffItsProfile
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two

set_option autoImplicit false

namespace APFOccupant.OnTheOriginal

open APFPaper1.Continuation APFOccupant.AnyRings APFOriented

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw : Context → Type*} {R : Context → Type*}
  (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
  (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
  (C : Context → NNReal) (g : Context)

/-- The reading of a raw possibility's class by a word is whether the word is in its profile. -/
theorem reading_a_class (w : WordFrom Frag g) (x : Raw g) :
    profileReading step resource calibration C g w (APFB01.physicalClass (Cont step resource calibration C g) x) =
      @decide (Cont step resource calibration C g x w) (Classical.propDecidable _) := rfl

/-- **1. B01's premise of statement 13, proved.** Original objects that every original word reads alike are one
object. -/
theorem the_profiles_readings_tell_original_objects_apart (o o' : Obj step resource calibration C g)
    (h : ∀ w, profileReading step resource calibration C g w o = profileReading step resource calibration C g w o') :
    o = o' := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep o
  obtain ⟨y, rfl⟩ := Quot.exists_rep o'
  apply Quot.sound
  funext w
  have e := h w
  exact propext (decide_eq_decide.1 e)

/-- **2. The whole-word budget reads no state,** so sameness of profile is sameness of execution on in-budget
words: the Auditor's form (020). -/
theorem one_profile_exactly_when_one_execution_on_in_budget_words (x x' : Raw g) :
    (∀ w, (Cont step resource calibration C g x w ↔ Cont step resource calibration C g x' w)) ↔
      ∀ w : WordFrom Frag g, calibration g (resource g w) ≤ C g →
        ((∃ z, Executes step w.2 x z) ↔ (∃ z, Executes step w.2 x' z)) := by
  constructor
  · intro h w hb
    have := h w
    simp only [Cont] at this
    constructor
    · intro e; exact (this.1 ⟨e, hb⟩).1
    · intro e; exact (this.2 ⟨e, hb⟩).1
  · intro h w
    simp only [Cont]
    constructor
    · rintro ⟨e, hb⟩; exact ⟨(h w hb).1 e, hb⟩
    · rintro ⟨e, hb⟩; exact ⟨(h w hb).2 e, hb⟩

/-- **3. Statement 13's record premise, with object and records pinned, is exactly D-OM on the family map.** With
`obj` the B01 class of the raw possibility `rep fam` and the records the profile's readings, `hrec` holds exactly
when families of one oriented multiplicity have one execution domain on in-budget words. -/
theorem the_record_premise_is_D_OM {n : ℕ} (rep : FamilyN n → Raw g) :
    (∀ w fam fam', omult oppN (tallyN fam) = omult oppN (tallyN fam') →
        profileReading step resource calibration C g w (APFB01.physicalClass _ (rep fam)) =
          profileReading step resource calibration C g w (APFB01.physicalClass _ (rep fam'))) ↔
      ∀ fam fam', omult oppN (tallyN fam) = omult oppN (tallyN fam') →
        ∀ w : WordFrom Frag g, calibration g (resource g w) ≤ C g →
          ((∃ z, Executes step w.2 (rep fam) z) ↔ (∃ z, Executes step w.2 (rep fam') z)) := by
  constructor
  · intro h fam fam' e
    rw [← one_profile_exactly_when_one_execution_on_in_budget_words]
    intro w
    have := h w fam fam' e
    rw [reading_a_class, reading_a_class] at this
    exact decide_eq_decide.1 this
  · intro h w fam fam' e
    rw [reading_a_class, reading_a_class]
    exact decide_eq_decide.2 ((one_profile_exactly_when_one_execution_on_in_budget_words
      step resource calibration C g _ _).2 (h fam fam' e) w)

/-- **4. The end at one tally, on the original occupant.** Statement 13 of row 528 with its object the original B01
class of `rep fam` and its records the original profile's readings: its B01 premise is statement 1 and its record
premise is D-OM on `rep` (statement 3). Given D-OM on `rep`, families of one tally are one original object. -/
theorem the_end_at_one_tally_on_the_original_occupant {n : ℕ} (rep : FamilyN n → Raw g)
    (hDOM : ∀ fam fam', omult oppN (tallyN fam) = omult oppN (tallyN fam') →
      ∀ w : WordFrom Frag g, calibration g (resource g w) ≤ C g →
        ((∃ z, Executes step w.2 (rep fam) z) ↔ (∃ z, Executes step w.2 (rep fam') z)))
    (fam fam' : FamilyN n) (h : tallyN fam = tallyN fam') :
    APFB01.physicalClass (Cont step resource calibration C g) (rep fam) =
      APFB01.physicalClass (Cont step resource calibration C g) (rep fam') :=
  families_of_one_tally_are_one (fun f => APFB01.physicalClass (Cont step resource calibration C g) (rep f))
    (fun w => profileReading step resource calibration C g w)
    (the_profiles_readings_tell_original_objects_apart step resource calibration C g)
    ((the_record_premise_is_D_OM step resource calibration C g rep).2 hDOM) fam fam' h

/-- **5. The same, on a selected sector only.** D-OM is asked only of the families of the sector (no member
records, the selected sector of 020); the end holds for them. -/
theorem the_end_at_one_tally_on_a_selected_sector {n : ℕ} (S : FamilyN n → Prop) (rep : FamilyN n → Raw g)
    (hDOM : ∀ fam fam', S fam → S fam' → omult oppN (tallyN fam) = omult oppN (tallyN fam') →
      ∀ w : WordFrom Frag g, calibration g (resource g w) ≤ C g →
        ((∃ z, Executes step w.2 (rep fam) z) ↔ (∃ z, Executes step w.2 (rep fam') z)))
    (fam fam' : FamilyN n) (hs : S fam) (hs' : S fam') (h : tallyN fam = tallyN fam') :
    APFB01.physicalClass (Cont step resource calibration C g) (rep fam) =
      APFB01.physicalClass (Cont step resource calibration C g) (rep fam') := by
  apply Quot.sound
  funext w
  exact propext (((one_profile_exactly_when_one_execution_on_in_budget_words step resource calibration C g _ _).2
    (hDOM fam fam' hs hs' (by rw [h]))) w)

/-- **6. From raw possibilities to families (the Seeker's direction).** Where each raw possibility of a sector is
given a family `famOf`, and D-OM holds through it, two raw possibilities whose families have one tally are one
original object. -/
theorem raw_possibilities_whose_families_have_one_tally_are_one_object {n : ℕ} (S : Raw g → Prop)
    (famOf : Raw g → FamilyN n)
    (hDOM : ∀ x x', S x → S x' → omult oppN (tallyN (famOf x)) = omult oppN (tallyN (famOf x')) →
      ∀ w : WordFrom Frag g, calibration g (resource g w) ≤ C g →
        ((∃ z, Executes step w.2 x z) ↔ (∃ z, Executes step w.2 x' z)))
    (x x' : Raw g) (hs : S x) (hs' : S x') (h : tallyN (famOf x) = tallyN (famOf x')) :
    APFB01.physicalClass (Cont step resource calibration C g) x =
      APFB01.physicalClass (Cont step resource calibration C g) x' := by
  apply Quot.sound
  funext w
  exact propext (((one_profile_exactly_when_one_execution_on_in_budget_words step resource calibration C g _ _).2
    (hDOM x x' hs hs' (by rw [h]))) w)

end APFOccupant.OnTheOriginal

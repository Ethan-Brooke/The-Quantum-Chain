/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_K3s_end_at_a_place_and_the_grids_end_on_the_original_occupant_their_B01_premise_proved_their_record_premise_D_OM_on_families_and_on_runs
title: K3's end at a place and the grid's end on the original occupant: their B01 premise proved, their record premise
 D-OM on families and on runs
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Auditor's 021 (the builder owns the ends' binder tables; the other ends reuse the
 binding of statement 13). The author to this seat, 2026-12-09 13:54 Pacific: "Yes - let's check our evolving
 framework against gauge and quantum form to ensure we aren't missing anything", answering "Shall I put K3's end at
 a place and the grid's end on the same binding next?" Imported: row 538 (the binding); row 528 (statement 5);
 row 529 (the grid's end said of the places the runs reach).
status: PROVED. D-OM, on families or on runs, the hop's keeping of one profile and record 108's condition are named
 hypotheses; none is supplied.
statement: in words. Fix one original context g, as in row 538.
 1. K3's end at a place on the original occupant: given D-OM on the family map, families of one number are one
    original object. Row 528's statement 5, with its object and records pinned and its B01 premise discharged.
 2. The grid's end on the original occupant. Take the places to be the original B01 classes reached from x0 by an
    original hop hopRaw, the records the original profile, and every place in the one context g. Row 529's B01
    premise is then row 538's statement 1, and its ruling-A premise holds by construction. Given that a hop keeps
    one profile one (hwell), D-OM on runs, and record 108's condition, each reached object has the count of any run
    that reaches it, and the counts are a grid of d axes.
note: What it changes. Of the seven ends, the three with a free object and free records (one tally, K3 at a place,
 the grid) are now said of the original occupant, up to named items. The other four (the members' sum, the field,
 K2, the circle) have no object to pin. WHAT IT DOES NOT SHOW. The family map; the original hop, or that it keeps one
 profile one; D-OM on families or on runs; record 108's condition. Ruling A holds here only because one context is
 fixed: that is the one-context restriction, not a reduction. Statement 6 of row 528 (the counts form, under call 3)
 is not rebound. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_the_end_at_one_tally_on_the_original_occupant_its_object_and_records_pinned_B01s_premise_proved_and_its_record_premise_exactly_D_OM_on_the_family_map
import Theorems.Thm_APFOriented_the_grids_end_said_of_the_places_the_runs_reach_so_no_call_says_every_place_is_reached_route_7_as_ruled

set_option autoImplicit false

namespace APFOccupant.OnTheOriginal

open APFPaper1.Continuation APFOccupant.AnyRings APFOriented

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw : Context → Type*} {R : Context → Type*}
  (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
  (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
  (C : Context → NNReal) (g : Context)

/-- **1. K3's end at a place, on the original occupant.** Row 528, statement 5, with its object the original B01 class
of `rep fam` and its records the original profile: given D-OM on `rep`, families of one number are one original
object. -/
theorem k3s_end_at_a_place_on_the_original_occupant {n : ℕ} (rep : FamilyN n → Raw g)
    (hDOM : ∀ fam fam', omult oppN (tallyN fam) = omult oppN (tallyN fam') →
      ∀ w : WordFrom Frag g, calibration g (resource g w) ≤ C g →
        ((∃ z, Executes step w.2 (rep fam) z) ↔ (∃ z, Executes step w.2 (rep fam') z)))
    (fam fam' : FamilyN n) (h : numN (tallyN fam) = numN (tallyN fam')) :
    APFB01.physicalClass (Cont step resource calibration C g) (rep fam) =
      APFB01.physicalClass (Cont step resource calibration C g) (rep fam') :=
  k3s_end_at_a_place_where_records_read_only_oriented_multiplicity
    (fun f => APFB01.physicalClass (Cont step resource calibration C g) (rep f))
    (fun w => profileReading step resource calibration C g w)
    (the_profiles_readings_tell_original_objects_apart step resource calibration C g)
    ((the_record_premise_is_D_OM step resource calibration C g rep).2 hDOM) fam fam' h

/-- **2. The grid's end, on the original occupant.** Row 529 with its places the original B01 classes reached from
`x₀` by an original hop `hopRaw`, its records the original profile, and its context the one context `g`. Its B01
premise is statement 1 of row 538; its ruling-A premise holds because every place is in `g`; its record premise is
D-OM on runs. What it takes: that a hop keeps one profile one (`hwell`), D-OM on runs, and record 108's condition.
Then the places reached are the grid: each reached object has the count of any run that reaches it, and every
count is reached. -/
theorem the_grids_end_on_the_original_occupant {d : ℕ} (hopRaw : Fin d × Bool → Raw g → Raw g) (x₀ : Raw g)
    (hwell : ∀ h x y, Cont step resource calibration C g x = Cont step resource calibration C g y →
      Cont step resource calibration C g (hopRaw h x) = Cont step resource calibration C g (hopRaw h y))
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (hDOM : ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ∀ v : WordFrom Frag g, calibration g (resource g v) ≤ C g →
        ((∃ z, Executes step v.2 (w.foldr hopRaw x₀) z) ↔ (∃ z, Executes step v.2 (w'.foldr hopRaw x₀) z)))
    (hnp : ∀ w, APFB01.physicalClass (Cont step resource calibration C g) (w.foldr hopRaw x₀) =
      APFB01.physicalClass (Cont step resource calibration C g) x₀ → cnt w = 0) :
    ∃ e : {p : Obj step resource calibration C g //
        ∃ w, APFB01.physicalClass (Cont step resource calibration C g) (w.foldr hopRaw x₀) = p} ≃ (Fin d → ℤ),
      ∀ w, e ⟨APFB01.physicalClass (Cont step resource calibration C g) (w.foldr hopRaw x₀), w, rfl⟩ = cnt w := by
  let prof := Cont step resource calibration C g
  let hop : Fin d × Bool → Obj step resource calibration C g → Obj step resource calibration C g := fun h =>
    Quot.lift (fun x => APFB01.physicalClass prof (hopRaw h x)) (fun x y hxy => Quot.sound (hwell h x y hxy))
  let reach : List (Fin d × Bool) → Obj step resource calibration C g :=
    fun w => APFB01.physicalClass prof (w.foldr hopRaw x₀)
  have hr0 : reach [] = APFB01.physicalClass prof x₀ := rfl
  have hrs : ∀ h w, reach (h :: w) = hop h (reach w) := fun _ _ => rfl
  have hOM : ∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      profileReading step resource calibration C g k (reach w) =
        profileReading step resource calibration C g k (reach w') := by
    intro k w w' e
    show @decide _ (Classical.propDecidable _) = @decide _ (Classical.propDecidable _)
    exact decide_eq_decide.2 ((one_profile_exactly_when_one_execution_on_in_budget_words
      step resource calibration C g _ _).2 (hDOM w w' e) k)
  obtain ⟨e, he0, hfw, hbw⟩ := APFOriented.Reached.the_places_the_runs_reach_are_the_grid hop
    (APFB01.physicalClass prof x₀) reach cnt hr0 hrs h0 hs
    (fun k => profileReading step resource calibration C g k) (fun _ => g)
    (the_profiles_readings_tell_original_objects_apart step resource calibration C g) (fun _ _ => rfl) hOM hnp
  refine ⟨e, fun w => ?_⟩
  induction w with
  | nil => rw [h0]; exact he0
  | cons h w ih =>
    rw [hs]
    obtain ⟨i, b⟩ := h
    cases b
    · have := hbw i ⟨reach w, w, rfl⟩ ⟨reach ((i, false) :: w), (i, false) :: w, rfl⟩ rfl
      rw [this, ih]; simp [sub_eq_neg_add]
    · have := hfw i ⟨reach w, w, rfl⟩ ⟨reach ((i, true) :: w), (i, true) :: w, rfl⟩ rfl
      rw [this, ih]; simp [add_comm]

end APFOccupant.OnTheOriginal

/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_row_540s_premise_D_OM_on_runs_is_exactly_the_two_local_laws_on_B01_classes_the_hop_back_undoes_the_hop_and_hops_commute_and_the_grids_end_on_the_original_occupant_from_them
title: Row 540's premise, D-OM on runs, is exactly the two local laws on B01 classes (the hop back undoes the hop,
 and hops commute); and the grid's end on the original occupant from them
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder's 359 (21:50, "yes on row 540": please type the tie of Sib 432's statement 8 to row 540's
 places) and the author to Sib, 2026-12-12 22:04 ("Type and check"). A direction, not a ruling. Used: row 540's
 the_grids_end_on_the_original_occupant, row 538's one_profile_exactly_when_one_execution_on_in_budget_words, row
 537's Obj (the B01 class under the original profile), B01's physicalClass; this packet's sixth file, statement 8.
status: PROVED (standard axioms). No definitions.
statement: in words. Fix one original context, a raw hop hopRaw that keeps one profile one (hwell), and a start x₀,
 as row 540 does.
 1. Two raw possibilities have one B01 class exactly when they run alike on every in-budget word.
 2. Row 540's premise, that runs of one oriented multiplicity run alike on every in-budget word, holds exactly when,
    from every raw possibility a run reaches, the hop back after the hop comes to the B01 class it started from, and
    any two forward hops in either order come to one B01 class.
 3. So row 540's end holds with its D-OM on runs replaced by those two laws on B01 classes.
note: What it shows. The sixth file's statement 8 said of row 540's places: the builder's premise on the original
 occupant is exactly the two local laws, said of the raw hop up to B01 class. Nothing about the laws themselves is
 shown; the eighth file found law 2 on file through record 191 at the circle and law 1 only on turns with the mirror,
 and neither is tied to hopRaw. No count change is claimed.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_K3s_end_at_a_place_and_the_grids_end_on_the_original_occupant_their_B01_premise_proved_their_record_premise_D_OM_on_families_and_on_runs
import Theorems.Thm_APFSib_on_runs_a_run_after_a_run_is_a_run_so_the_sentence_at_runs_gives_D_OM_on_runs_and_D_OM_on_runs_is_exactly_hops_commuting_and_the_hop_back_undoing_the_hop

set_option autoImplicit false

namespace APFSib.MobiusOccupant.RowFiveFortyTie

open APFPaper1.Continuation APFOriented APFSib.MobiusOccupant.GridRuns APFOccupant.OnTheOriginal

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw : Context → Type*} {R : Context → Type*}
  (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
  (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
  (C : Context → NNReal) (g : Context)

/-- 1. Two raw possibilities have one B01 class exactly when they run alike on every in-budget word. -/
theorem one_class_exactly_when_one_execution_on_in_budget_words (x x' : Raw g) :
    APFB01.physicalClass (Cont step resource calibration C g) x =
        APFB01.physicalClass (Cont step resource calibration C g) x' ↔
      ∀ v : WordFrom Frag g, calibration g (resource g v) ≤ C g →
        ((∃ z, Executes step v.2 x z) ↔ (∃ z, Executes step v.2 x' z)) := by
  rw [← one_profile_exactly_when_one_execution_on_in_budget_words step resource calibration C g x x']
  constructor
  · intro h w
    have e : Cont step resource calibration C g x = Cont step resource calibration C g x' :=
      congrArg (Quot.lift (Cont step resource calibration C g) (fun _ _ e => e)) h
    rw [e]
  · intro h
    apply Quot.sound
    funext w
    exact propext (h w)

/-- 2. **Row 540's premise is exactly the two local laws on B01 classes.** With the hop that `hwell` makes well
defined on B01 classes, row 540's D-OM on runs (runs of one oriented multiplicity run alike on every in-budget word)
holds exactly when, from every raw possibility a run reaches, the hop back after the hop comes to the B01 class it
started from, and any two forward hops in either order come to one B01 class. -/
theorem row_540s_premise_is_exactly_the_two_local_laws_on_B01_classes {d : ℕ}
    (hopRaw : Fin d × Bool → Raw g → Raw g) (x₀ : Raw g)
    (hwell : ∀ h x y, Cont step resource calibration C g x = Cont step resource calibration C g y →
      Cont step resource calibration C g (hopRaw h x) = Cont step resource calibration C g (hopRaw h y)) :
    (∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ∀ v : WordFrom Frag g, calibration g (resource g v) ≤ C g →
        ((∃ z, Executes step v.2 (w.foldr hopRaw x₀) z) ↔ (∃ z, Executes step v.2 (w'.foldr hopRaw x₀) z))) ↔
      ((∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
          APFB01.physicalClass (Cont step resource calibration C g) (hopRaw (hopBack h) (hopRaw h (w.foldr hopRaw x₀))) =
            APFB01.physicalClass (Cont step resource calibration C g) (w.foldr hopRaw x₀)) ∧
        ∀ (i j : Fin d) (w : List (Fin d × Bool)),
          APFB01.physicalClass (Cont step resource calibration C g) (hopRaw (i, true) (hopRaw (j, true) (w.foldr hopRaw x₀))) =
            APFB01.physicalClass (Cont step resource calibration C g)
              (hopRaw (j, true) (hopRaw (i, true) (w.foldr hopRaw x₀)))) := by
  let prof := Cont step resource calibration C g
  let hop : Fin d × Bool → Obj step resource calibration C g → Obj step resource calibration C g := fun h =>
    Quot.lift (fun x => APFB01.physicalClass prof (hopRaw h x)) (fun x y hxy => Quot.sound (hwell h x y hxy))
  let reach : List (Fin d × Bool) → Obj step resource calibration C g :=
    fun w => APFB01.physicalClass prof (w.foldr hopRaw x₀)
  have hrs : ∀ h w, reach (h :: w) = hop h (reach w) := fun _ _ => rfl
  have e8 := one_place_for_one_oriented_multiplicity_exactly_when_the_hop_back_undoes_the_hop_and_hops_commute
    hop reach hrs
  have hL : (∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ∀ v : WordFrom Frag g, calibration g (resource g v) ≤ C g →
        ((∃ z, Executes step v.2 (w.foldr hopRaw x₀) z) ↔ (∃ z, Executes step v.2 (w'.foldr hopRaw x₀) z))) ↔
      ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') → reach w = reach w' := by
    constructor
    · intro hD w w' e
      exact (one_class_exactly_when_one_execution_on_in_budget_words step resource calibration C g _ _).2 (hD w w' e)
    · intro hD w w' e
      exact (one_class_exactly_when_one_execution_on_in_budget_words step resource calibration C g _ _).1 (hD w w' e)
  exact hL.trans e8

/-- 3. **The grid's end on the original occupant, from the two laws on B01 classes.** Row 540's end with its D-OM
on runs replaced by the two local laws on B01 classes. -/
theorem the_grids_end_on_the_original_occupant_from_the_two_laws_on_B01_classes {d : ℕ}
    (hopRaw : Fin d × Bool → Raw g → Raw g) (x₀ : Raw g)
    (hwell : ∀ h x y, Cont step resource calibration C g x = Cont step resource calibration C g y →
      Cont step resource calibration C g (hopRaw h x) = Cont step resource calibration C g (hopRaw h y))
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (hback : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      APFB01.physicalClass (Cont step resource calibration C g) (hopRaw (hopBack h) (hopRaw h (w.foldr hopRaw x₀))) =
        APFB01.physicalClass (Cont step resource calibration C g) (w.foldr hopRaw x₀))
    (hcomm : ∀ (i j : Fin d) (w : List (Fin d × Bool)),
      APFB01.physicalClass (Cont step resource calibration C g) (hopRaw (i, true) (hopRaw (j, true) (w.foldr hopRaw x₀))) =
        APFB01.physicalClass (Cont step resource calibration C g) (hopRaw (j, true) (hopRaw (i, true) (w.foldr hopRaw x₀))))
    (hnp : ∀ w, APFB01.physicalClass (Cont step resource calibration C g) (w.foldr hopRaw x₀) =
      APFB01.physicalClass (Cont step resource calibration C g) x₀ → cnt w = 0) :
    ∃ e : {p : Obj step resource calibration C g //
        ∃ w, APFB01.physicalClass (Cont step resource calibration C g) (w.foldr hopRaw x₀) = p} ≃ (Fin d → ℤ),
      ∀ w, e ⟨APFB01.physicalClass (Cont step resource calibration C g) (w.foldr hopRaw x₀), w, rfl⟩ = cnt w :=
  the_grids_end_on_the_original_occupant step resource calibration C g hopRaw x₀ hwell cnt h0 hs
    ((row_540s_premise_is_exactly_the_two_local_laws_on_B01_classes step resource calibration C g hopRaw x₀ hwell).2
      ⟨hback, hcomm⟩) hnp

end APFSib.MobiusOccupant.RowFiveFortyTie

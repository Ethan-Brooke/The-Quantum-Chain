/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-07; not gated, not reviewed)
name: APFSib_step_1c_D8_tried_a_process_that_keeps_no_record_erases_nothing_held_fails_at_a_place_and_holds_where_every_record_free_step_is_rest_reentry_or_a_tick
title: Step 1c. D8 tried: "a process that keeps no record erases nothing held" fails at a place, and holds where
 every record-free step is a rest, a re-entry or a tick
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The builder's PLAN of 2026-12-07 13:12, step 1c ("D8, a process that keeps no record
 erases nothing held, tried as a theorem ... It may fail. Say so if it does"), assigned to this seat by his MSG
 148 on the author's direction of 13:04; the author to this seat, 13:42: "Proceed". A direction; not a ruling.
 ON FILE AND USED: row 467 (`erasingPlace`, `a_held_difference_is_never_lost`, `knockOnlyPlace`); the tree's
 `a_word_that_keeps_no_record_is_one_to_one` (two ways on the grid); row 472.
status: PROVED, of SUPPLIED data. Nothing is derived from the six inputs.
statement: in words.
 1. At a place, the erasing step keeps no committed record along any future of erasing, from any state.
 2. Yet it erases a held difference: two different pairs become one after one step.
 3. So D8, read with "keeps no record" as "keeps no committed record", fails at a place.
 4. Under way (a), every future erases nothing held, record or no record (row 467).
 5. So at a place D8 holds exactly where the record-free steps are rests or re-entries: of the three steps of
    row 466's world, the one that keeps no record and erases is the one that breaks way (a).
 6. On the grid of two ways, a word that keeps no record erases nothing: every record-free fragment there is a
    tick, and every tick is one to one (the tree's theorem, carried).
note: What it shows. D8 is not a consequence of keeping no record. It holds in a world whose record-free steps
 are all reversible: rests and re-entries at a place, ticks on the grid. An erasing step that keeps no
 committed record breaks it. That is Landauer's point in this world's terms: erasure is not record-free; its
 difference goes somewhere. For D8 to hold of a world, either erasing steps are excluded (way (a), or the
 grid's fragment list), or erasing is booked as keeping a record. WHAT IT DOES NOT SHOW. Which of those the
 author would choose. Anything of the ring's families. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses,
 is discharged.
-/
import Theorems.Thm_APFClosedWorld_under_calls_44_and_45_as_named_hypotheses_if_each_occupant_step_rests_or_reenters_its_marks_closure_holds_at_a_place_the_second_clause_follows_and_rest_is_needed
import Theorems.Thm_APFPaper6_two_ways_on_the_grid_makings_across_places_and_record_free_words_one_to_one

set_option autoImplicit false

namespace APFSib.DEightTried

open APFClosedWorld.Occupant APFClosedWorld.RestOrKnock APFPaper1.Continuation APFPaper5.K2

/-- Along a future of erasing, the pair is unmarked from the first step on. -/
theorem after_an_erase_the_pair_is_unmarked (x : Bool × Bool) (t : Nat) :
    erasingPlace.run (fun _ => Step3.erase) x (t + 1) = (false, false) := by
  simp [Place.run, erasingPlace, step3]

/-- **1. The erasing step keeps no committed record along any future of erasing, from any state.** -/
theorem the_erasing_step_keeps_no_committed_record (x : Bool × Bool) (t : Nat) (i : Bool) :
    ¬ erasingPlace.recordProfile x (fun _ => Step3.erase) t i := by
  rintro ⟨hrest, hkeep⟩
  have h := hkeep t le_rfl (by omega)
  cases t with
  | zero =>
    have e : erasingPlace.out (erasingPlace.run (fun _ => Step3.erase) x 1) =
        erasingPlace.out (erasingPlace.run (fun _ => Step3.erase) x 0) := hrest
    rw [after_an_erase_the_pair_is_unmarked x 0] at e
    have hx : x = (false, false) := by simpa [erasingPlace, Place.run] using e.symm
    subst hx
    cases i <;> simp [Place.outAt, Place.run, erasingPlace] at h
  | succ n =>
    have e := after_an_erase_the_pair_is_unmarked x n
    cases i <;> simp only [Place.outAt, e, if_true, if_false, Bool.false_eq_true] at h
    · simp [erasingPlace] at h
    · simp [erasingPlace] at h

/-- **2. Yet it erases a held difference.** -/
theorem the_erasing_step_erases_a_held_difference :
    erasingPlace.out (true, false) ≠ erasingPlace.out (false, false) ∧
      erasingPlace.out (erasingPlace.run (fun _ => Step3.erase) (true, false) 1) =
        erasingPlace.out (erasingPlace.run (fun _ => Step3.erase) (false, false) 1) := by
  refine ⟨by simp [erasingPlace], ?_⟩
  rw [after_an_erase_the_pair_is_unmarked, after_an_erase_the_pair_is_unmarked]

/-- **3. So D8, with "keeps no record" read as "keeps no committed record", fails at a place.** -/
theorem D8_from_keeping_no_committed_record_fails_at_a_place :
    ¬ ∀ (X K : Type) (P : Place X K) (k : K),
      (∀ (x : X) (t : Nat) (i : Bool), ¬ P.recordProfile x (fun _ => k) t i) →
      ∀ (x y : X) (t : Nat), P.out x ≠ P.out y →
        P.out (P.run (fun _ => k) x t) ≠ P.out (P.run (fun _ => k) y t) := by
  intro hD8
  exact hD8 _ _ erasingPlace Step3.erase the_erasing_step_keeps_no_committed_record (true, false) (false, false)
    1 the_erasing_step_erases_a_held_difference.1 the_erasing_step_erases_a_held_difference.2

/-- **4. Under way (a), every future erases nothing held, record or no record.** -/
theorem under_way_a_no_future_erases_anything_held {X K : Type} (P : Place X K) (hO : OccupantSteps P)
    (σ : Nat → K) (x y : X) (hxy : P.out x ≠ P.out y) (t : Nat) :
    P.out (P.run σ x t) ≠ P.out (P.run σ y t) :=
  a_held_difference_is_never_lost P hO σ x y hxy t

/-- **5. In row 466's world, the step that keeps no record and erases is the one that breaks way (a):** rest and
the knock each erase nothing along their own futures, and erasing does. -/
theorem of_rest_knock_and_erase_only_erasing_erases (k : Step3) :
    (∀ (x y : Bool × Bool) (t : Nat), x ≠ y →
      erasingPlace.out (erasingPlace.run (fun _ => k) x t) ≠ erasingPlace.out (erasingPlace.run (fun _ => k) y t))
      ↔ k ≠ Step3.erase := by
  constructor
  · rintro h rfl
    exact h (true, false) (false, false) 1 (by simp) (the_erasing_step_erases_a_held_difference.2)
  · intro hk x y t hxy
    have hP : OccupantSteps (⟨id, fun _ => step3 k⟩ : Place (Bool × Bool) Unit) := by
      refine ⟨fun _ => ?_, fun _ a b e => by simp only [id] at e ⊢; rw [e]⟩
      cases k with
      | rest => exact Or.inl (fun z => by simp [step3])
      | knock => exact Or.inr (fun z => by simp [step3])
      | erase => exact absurd rfl hk
    have e : ∀ z, erasingPlace.run (fun _ => k) z t =
        (⟨id, fun _ => step3 k⟩ : Place (Bool × Bool) Unit).run (fun _ => ()) z t := by
      intro z
      induction t with
      | zero => rfl
      | succ n ih => simp only [Place.run]; rw [← ih]; rfl
    simp only [erasingPlace, id] at *
    rw [e x, e y]
    exact a_held_difference_is_never_lost _ hP (fun _ => ()) x y hxy t

/-- **6. On the grid of two ways, a word that keeps no record erases nothing** (the tree's theorem, carried):
two states that end alike under it were one. -/
theorem on_the_grid_a_word_that_keeps_no_record_erases_nothing (k : APFPaper6.TwoWaysGrid.Ctx)
    {g h : APFPaper6.TwoWaysGrid.Ctx} (W : Word APFPaper6.TwoWaysGrid.Fr g h)
    (hk : keptByFragments (Rec := fun _ => APFPaper6.TwoWaysGrid.Rc) APFPaper6.TwoWaysGrid.keptFrag k W = ∅)
    (x x' y : APFPaper6.TwoWaysGrid.St)
    (hx : Executes APFPaper6.TwoWaysGrid.step W x y) (hx' : Executes APFPaper6.TwoWaysGrid.step W x' y) :
    x = x' :=
  APFPaper6.TwoWaysGrid.a_word_that_keeps_no_record_is_one_to_one k W hk x x' y hx hx'

end APFSib.DEightTried

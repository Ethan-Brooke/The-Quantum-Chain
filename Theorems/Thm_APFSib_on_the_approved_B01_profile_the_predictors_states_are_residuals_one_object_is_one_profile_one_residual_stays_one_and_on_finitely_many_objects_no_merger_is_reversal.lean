/-
APF Foundation Ledger — private research, Sib
name: APFSib_on_the_approved_B01_profile_the_predictors_states_are_residuals_one_object_is_one_profile_one_residual_stays_one_and_on_finitely_many_objects_no_merger_is_reversal
title: On the approved B01 profile the predictor's states are residuals: one object is one profile, one residual stays one, and on finitely many objects no merger is reversal
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Builder 536, item 1, on the author's word (22:18; 22:34 "Yes"). Sib 611's statements 1, 2 and 4, restated on
 APFOccupant.OnTheOriginal.Obj, whose profile is Paper 1's whole-word budgeted class Cont. Auditor 223's premise
 for statement 4 kept: one map on one finite set.
status: theorems on supplied definitions, for any world given as Paper 1 continuation words.
statement:
 1. Two raw possibilities have one original object exactly when they have one original profile.
 2. The object is the residual at the empty word: the predictor's states at the start are B01's original objects,
    by an equivalence that takes each start's class to its object.
 3. The residual after any word is read off the object: raw possibilities of one object have one residual after
    every word.
 4. One residual stays one: two histories with one residual have one residual after any further word, and the
    residual after a word followed by another is the first residual read after the second word.
 5. A residual is the paid future: the further word runs from a room the history reached, and the whole word,
    spent prefix included, fits the start's capacity.
 6. On finitely many original objects, an operation that respects profiles merges none exactly when it has an
    inverse on objects.
 7. Control, a toy world with one room: the empty history and a one-fragment history reach the same room and have
    different residuals. The spent key parts them; a room alone does not fix a future on this profile.
 8. What the start fixes and no move changes holds at every state: a property of profiles that the start's
    profile has, and that every single fragment keeps when it is taken off the front, holds of the residual after
    every word.
note: What it does not show: which operations a world on file runs, that the predictor on any world on file has
 finitely many objects, or that the Seeker's results are reproduced; that is the test list of Builder 536, item 3.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheResidualOfB01sOriginalProfileByAWordAnOperationOnObjectsAndAToyWorldWithASpentKey
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

namespace APFSib.OriginalResidual

open APFPaper1.Continuation APFOccupant.OnTheOriginal

variable {Context : Type} {Frag : Context → Context → Type} {Raw : Context → Type} {R : Context → Type}
  (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
  (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
  (C : Context → NNReal)

/-- 1. One original object exactly when one original profile. -/
theorem one_object_exactly_when_one_original_profile (g : Context) (x y : Raw g) :
    APFB01.physicalClass (Cont step resource calibration C g) x =
      APFB01.physicalClass (Cont step resource calibration C g) y ↔
    Cont step resource calibration C g x = Cont step resource calibration C g y := by
  constructor
  · intro h
    have e : Equivalence (fun a b : Raw g =>
        Cont step resource calibration C g a = Cont step resource calibration C g b) :=
      ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    exact (e.eqvGen_iff).1 (Quot.eqvGen_exact h)
  · intro h
    exact Quot.sound h

/-- 2. The object is the residual at the empty word. -/
theorem the_object_is_the_residual_at_the_empty_word (g : Context) (x : Raw g) :
    residual step resource calibration C x (Word.nil g) = Cont step resource calibration C g x := rfl

/-- 2. So the predictor's states at the start are B01's original objects. -/
theorem the_predictors_states_at_the_start_are_the_original_objects (g : Context) :
    ∃ e : Obj step resource calibration C g ≃
        Quot (fun x y : Raw g => residual step resource calibration C x (Word.nil g) =
          residual step resource calibration C y (Word.nil g)),
      ∀ x : Raw g, e (APFB01.physicalClass (Cont step resource calibration C g) x) = Quot.mk _ x :=
  ⟨Equiv.refl _, fun _ => rfl⟩

/-- 3. The residual after any word is read off the object. -/
theorem the_residual_after_any_word_is_read_off_the_object (g h : Context) (v : Word Frag g h) :
    ∃ r : Obj step resource calibration C g → WordFrom Frag h → Prop,
      ∀ x : Raw g, r (APFB01.physicalClass (Cont step resource calibration C g) x) =
        residual step resource calibration C x v :=
  ⟨Quot.lift (fun x => residual step resource calibration C x v)
    (fun x y (hxy : Cont step resource calibration C g x = Cont step resource calibration C g y) => by
      funext q
      simp only [residual, hxy]), fun _ => rfl⟩

/-- 4. A residual read after a further word is the residual after both words. -/
theorem a_residual_read_after_a_further_word_is_the_residual_after_both {g h k : Context} (x : Raw g)
    (v : Word Frag g h) (u : Word Frag h k) :
    residual step resource calibration C x (v.append u) =
      fun q => residual step resource calibration C x v ⟨q.1, u.append q.2⟩ := by
  funext q
  simp only [residual, Word.append_assoc]

/-- 4. One residual stays one after any further word. -/
theorem one_residual_stays_one_after_any_further_word {g h k : Context} (x y : Raw g)
    (v v' : Word Frag g h)
    (hv : residual step resource calibration C x v = residual step resource calibration C y v')
    (u : Word Frag h k) :
    residual step resource calibration C x (v.append u) =
      residual step resource calibration C y (v'.append u) := by
  rw [a_residual_read_after_a_further_word_is_the_residual_after_both,
    a_residual_read_after_a_further_word_is_the_residual_after_both, hv]

/-- 5. A residual is the paid future: the further word runs from a room the history reached, and the whole word
fits the start's capacity. -/
theorem a_residual_is_the_paid_future {g h : Context} (x : Raw g) (v : Word Frag g h) (q : WordFrom Frag h) :
    residual step resource calibration C x v q ↔
      (∃ y : Raw h, Executes step v x y ∧ ∃ z : Raw q.1, Executes step q.2 y z) ∧
        calibration g (resource g ⟨q.1, v.append q.2⟩) ≤ C g := by
  simp only [residual, Cont]
  constructor
  · rintro ⟨⟨z, hz⟩, hc⟩
    obtain ⟨y, hv, hq⟩ := (executes_append step v q.2 x z).1 hz
    exact ⟨⟨y, hv, z, hq⟩, hc⟩
  · rintro ⟨⟨y, hv, z, hq⟩, hc⟩
    exact ⟨⟨z, (executes_append step v q.2 x z).2 ⟨y, hv, hq⟩⟩, hc⟩

/-- 6. On finitely many original objects, merging none is having an inverse on objects. -/
theorem on_finitely_many_objects_merging_none_is_reversal (g : Context)
    [Finite (Obj step resource calibration C g)] (F : Raw g → Raw g)
    (hF : RespectsProfiles step resource calibration C g F) :
    Function.Injective (onObj step resource calibration C g F hF) ↔
      ∃ G : Obj step resource calibration C g → Obj step resource calibration C g,
        Function.LeftInverse G (onObj step resource calibration C g F hF) ∧
          Function.RightInverse G (onObj step resource calibration C g F hF) := by
  constructor
  · intro hi
    exact Function.bijective_iff_has_inverse.1 (Finite.injective_iff_bijective.1 hi)
  · rintro ⟨G, hl, -⟩
    exact hl.injective

/-- 8. A property every single move keeps holds of the residual of any profile after any word. -/
theorem a_property_every_move_keeps_holds_after_every_word
    (Pr : (h : Context) → (WordFrom Frag h → Prop) → Prop)
    (keep : ∀ (h k : Context) (f : Frag h k) (P : WordFrom Frag h → Prop),
      Pr h P → Pr k (fun q => P ⟨q.1, Word.cons f q.2⟩))
    {g h : Context} (v : Word Frag g h) :
    ∀ P : WordFrom Frag g → Prop, Pr g P → Pr h (residualOf P v) := by
  induction v with
  | nil g => intro P hP; exact hP
  | cons f w ih =>
    intro P hP
    exact ih _ (keep _ _ f P hP)

/-- 8. So what the start fixes and no move changes holds at every state: if the original profile of the start
has the property and every move keeps it, the residual after every word has it. -/
theorem what_the_start_fixes_and_no_move_changes_holds_at_every_state
    (Pr : (h : Context) → (WordFrom Frag h → Prop) → Prop)
    (keep : ∀ (h k : Context) (f : Frag h k) (P : WordFrom Frag h → Prop),
      Pr h P → Pr k (fun q => P ⟨q.1, Word.cons f q.2⟩))
    {g : Context} (x : Raw g) (hx : Pr g (Cont step resource calibration C g x)) {h : Context}
    (v : Word Frag g h) : Pr h (residual step resource calibration C x v) :=
  a_property_every_move_keeps_holds_after_every_word Pr keep v _ hx

/-- 7. Control: in the toy world the empty history and a one-fragment history reach the same room, and the spent key
parts their residuals. -/
theorem in_the_toy_world_one_room_two_residuals_the_spent_key_parts_them :
    Executes toyStep toyOne () () ∧
    residual (Raw := fun _ => Unit) toyStep toyResource toyCalibration toyCapacity () (Word.nil ()) ⟨(), toyOne⟩ ∧
    ¬ residual (Raw := fun _ => Unit) toyStep toyResource toyCalibration toyCapacity () toyOne ⟨(), toyOne⟩ := by
  refine ⟨⟨(), trivial, rfl⟩, ⟨⟨(), (), trivial, rfl⟩, ?_⟩, ?_⟩
  · simp [toyCalibration, toyResource, toyCapacity, wordLength, toyOne, Word.append]
  · rintro ⟨-, hc⟩
    simp [toyCalibration, toyResource, toyCapacity, wordLength, toyOne, Word.append] at hc

end APFSib.OriginalResidual

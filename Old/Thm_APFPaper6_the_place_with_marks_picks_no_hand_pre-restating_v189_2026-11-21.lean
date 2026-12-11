/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_place_with_marks_picks_no_hand
title: The one-hand test at the place with three marks: a word can follow a raw state exactly when the word with every side renamed can follow the mirror image, so nothing at the place picks a hand; and the mirror image taken twice is the reverse
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The world ledger, mismatch 4: "The bank's gauge template is one-handed; the
 world has both hands in equal numbers ... Test: when records enter the world, one hand has to be picked
 out. If it is not, the clash goes to the author." This seat's NOTE_derivation_pass_77 (the mirror
 partners; the word "hand" by hand) and NOTE_derivation_pass_86, section 8 (the remark was by hand).
 Codebank: the gauge template's one-handed carrier is read from what cannot be undone (as recorded in
 pass 77; not re-read in this pass).
status: PROVED of a SUPPLIED world. No declared input is consumed. THE TEST'S OUTCOME: no hand is picked
 out at the place with marks, though makings there cannot be undone. The clash of mismatch 4 stands and
 goes to the author. Read as: exchanging the two sides of every mark at once is the turning over of all
 three axes; that this is what "the other hand" means is this seat's reading.
consumes_inputs: none.
statement:
 - (the_kind_of_the_mirror_number) the mirror image of a number has each side shut exactly where the
   number has the other side of that mark shut.
 - (the_mirror_image_taken_twice_is_the_reverse)
 - (a_fragment_runs_on_the_mirror_image, what_can_run_can_run_on_the_mirror_image)
 - (renaming_every_side_twice_is_doing_nothing)
 - (the_place_with_marks_picks_no_hand) a word can follow a raw state exactly when the word with every
   side renamed can follow the mirror image of that state.
not claimed: that the grid world as a whole picks no hand; anything about the mirror partners of pass
 77, which need more than one place. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_MarkWorldEightKindsMirrorAndWeights
import Theorems.Thm_APFPaper6_what_is_held_at_a_mark_is_the_records_and_the_kind

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

/-- The mirror image of a number has each side shut exactly where the number has the other side of
that mark shut. -/
theorem the_kind_of_the_mirror_number (q : Num4) (j : Fin 3) (s : Bool) :
    kindOf (flipNum q) (j, s) = kindOf q (j, !s) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a_side_after_turns_is_shut_iff q
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := a_side_after_turns_is_shut_iff (flipNum q)
  have key : ∀ (P Q : Prop) (b c : Bool), (b = true ↔ P) → (c = true ↔ Q) → (P ↔ Q) → b = c :=
    fun P Q b c hb hc hpq => Bool.eq_iff_iff.mpr (hb.trans (hpq.trans hc.symm))
  rcases every_mark_counted_from_here j with rfl | rfl | rfl <;> cases s
  · exact key _ _ _ _ b2 a1
      ⟨fun h => by simp only [flipNum] at h; omega, fun h => by simp only [flipNum]; omega⟩
  · exact key _ _ _ _ b1 a2
      ⟨fun h => by simp only [flipNum] at h; omega, fun h => by simp only [flipNum]; omega⟩
  · exact key _ _ _ _ b4 a3
      ⟨fun h => by simp only [flipNum] at h; omega, fun h => by simp only [flipNum]; omega⟩
  · exact key _ _ _ _ b3 a4
      ⟨fun h => by simp only [flipNum] at h; omega, fun h => by simp only [flipNum]; omega⟩
  · exact key _ _ _ _ b6 a5
      ⟨fun h => by simp only [flipNum] at h; omega, fun h => by simp only [flipNum]; omega⟩
  · exact key _ _ _ _ b5 a6
      ⟨fun h => by simp only [flipNum] at h; omega, fun h => by simp only [flipNum]; omega⟩

/-- The mirror image taken twice is the reverse. -/
theorem the_mirror_image_taken_twice_is_the_reverse (q : Num4) :
    flipNum (flipNum q) = nscale (-1) q := by
  ext <;> simp only [flipNum, nscale] <;> ring

/-- A fragment that runs from a raw state runs, with its side renamed, from every raw state whose
records and kind are the mirror image; and the two states left are mirror images in the same way. -/
theorem a_fragment_runs_on_the_mirror_image {h k : Fin 3} (f : Fr h k) (x x' : St)
    (hrec : ∀ r : Rc, x'.1 r = x.1 (r.1, !r.2))
    (hk : ∀ (j : Fin 3) (s : Bool), kindOf x'.2 (j, s) = kindOf x.2 (j, !s)) (hr : runs f x) :
    runs (mirrorFr f) x' ∧ (∀ r : Rc, (act (mirrorFr f) x').1 r = (act f x).1 (r.1, !r.2)) ∧
      ∀ (j : Fin 3) (s : Bool), kindOf (act (mirrorFr f) x').2 (j, s) = kindOf (act f x).2 (j, !s) := by
  cases f with
  | rd s =>
      refine ⟨?_, hrec, hk⟩
      show x'.1 (h, !s) = true
      rw [hrec]
      have hr' : x.1 (h, s) = true := hr
      simpa using hr'
  | mk s =>
      have ho : SideOpen s x.2 := hr
      have e0 : kindOf x'.2 (0, !s) = kindOf x.2 (0, s) := by
        rw [hk]
        simp
      have ho' : SideOpen (!s) x'.2 := by
        apply (a_side_is_shut_iff_it_is_not_open (!s) x'.2).mp
        show kindOf x'.2 (0, !s) = false
        rw [e0]
        exact (a_side_is_shut_iff_it_is_not_open s x.2).mpr ho
      refine ⟨ho', ?_, ?_⟩
      · intro r
        show Function.update x'.1 (h, !s) true r = Function.update x.1 (h, s) true (r.1, !r.2)
        by_cases hr1 : r = (h, !s)
        · rw [hr1]
          simp
        · have hr2 : (r.1, !r.2) ≠ (h, s) := by
            intro e
            apply hr1
            have e1 : r.1 = h := (Prod.mk.inj e).1
            have e2 : (!r.2) = s := (Prod.mk.inj e).2
            exact Prod.ext e1 (by rw [← e2]; simp)
          rw [Function.update_of_ne hr1, Function.update_of_ne hr2, hrec]
      · intro j t
        show kindOf (partOn (!s) x'.2) (j, t) = kindOf (partOn s x.2) (j, !t)
        rw [the_kind_after_a_making (!s) _ ho', the_kind_after_a_making s _ ho]
        cases s <;> cases t <;> simp
  | cross =>
      refine ⟨trivial, hrec, ?_⟩
      intro j s
      show kindOf (relay x'.2) (j, s) = kindOf (relay x.2) (j, !s)
      rw [the_kind_after_a_turn_is_the_kind_moved_on_one_mark,
        the_kind_after_a_turn_is_the_kind_moved_on_one_mark, hk]

/-- A word that runs from a raw state runs, with every side renamed, from every raw state whose records
and kind are the mirror image. -/
theorem what_can_run_can_run_on_the_mirror_image : {g h : Fin 3} → (W : Word Fr g h) →
    ∀ x x' : St, (∀ r : Rc, x'.1 r = x.1 (r.1, !r.2)) →
      (∀ (j : Fin 3) (s : Bool), kindOf x'.2 (j, s) = kindOf x.2 (j, !s)) →
      (∃ y : St, Executes step W x y) → ∃ y' : St, Executes step (mirrorWord W) x' y'
  | _, _, Word.nil _, _, x', _, _, _ => ⟨x', rfl⟩
  | _, _, @Word.cons _ _ _ _ _ f w, x, x', hrec, hk, hex => by
      obtain ⟨y, y1, ⟨hr, e1⟩, hrest⟩ := hex
      obtain ⟨hr', a1, a2⟩ := a_fragment_runs_on_the_mirror_image f x x' hrec hk hr
      have hrest' : Executes step w (act f x) y := by
        rw [← e1]
        exact hrest
      obtain ⟨y', hy'⟩ :=
        what_can_run_can_run_on_the_mirror_image w (act f x) (act (mirrorFr f) x') a1 a2
          ⟨y, hrest'⟩
      exact ⟨y', act (mirrorFr f) x', ⟨hr', rfl⟩, hy'⟩

/-- Renaming every side twice is doing nothing. -/
theorem renaming_every_side_twice_is_doing_nothing : {g h : Fin 3} → (W : Word Fr g h) →
    mirrorWord (mirrorWord W) = W
  | _, _, Word.nil _ => rfl
  | _, _, @Word.cons _ _ _ _ _ f w => by
      show Word.cons (mirrorFr (mirrorFr f)) (mirrorWord (mirrorWord w)) = Word.cons f w
      rw [renaming_every_side_twice_is_doing_nothing w]
      cases f <;> simp [mirrorFr]

/-- THE ONE-HAND TEST. A word can follow a raw state exactly when the word with every side renamed can
follow the mirror image of that state. Nothing that can follow at the place tells a state from its
mirror image, once the sides are renamed: the place picks no hand. -/
theorem the_place_with_marks_picks_no_hand (g : Fin 3) (x : St) (w : WordFrom Fr g) :
    InClass g x w ↔ InClass g (mirrorSt x) ⟨w.1, mirrorWord w.2⟩ := by
  constructor
  · rintro ⟨hex, _⟩
    exact ⟨what_can_run_can_run_on_the_mirror_image w.2 x (mirrorSt x) (fun _ => rfl)
      (fun j s => the_kind_of_the_mirror_number x.2 j s) hex, in_budget _ _⟩
  · rintro ⟨hex, _⟩
    have h := what_can_run_can_run_on_the_mirror_image (mirrorWord w.2) (mirrorSt x) x
      (fun r => by show x.1 r = x.1 ((r.1, !r.2).1, !(r.1, !r.2).2); simp)
      (fun j s => by
        show kindOf x.2 (j, s) = kindOf (flipNum x.2) (j, !s)
        rw [the_kind_of_the_mirror_number]
        simp) hex
    rw [renaming_every_side_twice_is_doing_nothing] at h
    exact ⟨h, in_budget _ _⟩

end APFPaper6.MarkWorld

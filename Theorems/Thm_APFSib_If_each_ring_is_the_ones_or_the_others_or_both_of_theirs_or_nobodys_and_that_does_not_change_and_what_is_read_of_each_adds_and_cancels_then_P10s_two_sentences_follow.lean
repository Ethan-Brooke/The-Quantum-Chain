/-
name: APFSib_If_each_ring_is_the_ones_or_the_others_or_both_of_theirs_or_nobodys_and_that_does_not_change_and_what_is_read_of_each_adds_and_cancels_then_P10s_two_sentences_follow
title: If each ring is the ones or the others or both of theirs or nobodys and that does not change, and what is read of each adds and cancels, then P10s two sentences follow
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, whose ring is it (Closet sib/Research/P10_from_one_sentence_2026-12-23, WhoseRing.lean), 23 December 2026, 13:47, message 672; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. it_goes_by_the_two: how such a ring stands goes by how the two stand, over every run of steps.
 2. of_rings, P10_from_whose_ring: the pairs of the two numbers, and a turn of either the same turn.
 3. two_steps_of_mine: after two of my steps a ring of mine is turned right over, and one that is not mine is as it was.
 4. the_five_are_nobodys_for_long: that whose ring it is does not change is needed.
note: What is read of the two is read of rings, one by one, and added: that is a premise. So is that what is read of each of the two adds and cancels. The Auditor has not classed them yet. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhoseRingItIs
import Theorems.Thm_APFSib_If_what_stands_between_two_is_rings_given_only_how_the_two_stand_and_all_that_is_read_adds_and_cancels_then_P10s_two_sentences_follow_and_no_more_is_asked_of_the_rings
import Definitions.Def_APFSib_RingsOfEightMarksBetweenTwoOverEveryRunOfSteps

set_option autoImplicit false

namespace APFSib.WhoseRing

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFSib.OneSentence APFAuditor.Paths300

/-- **1. So how it stands goes by how the two stand,** over every run of steps. -/
theorem it_goes_by_the_two {a b : Bool} {z : Hist → Stand} (w : Whose a b z) (h : Hist) :
    z h = moved a (pos h).1 (moved b (pos h).2 (z [])) := by
  have k : ∀ (a b : Bool) (x y q : Stand), (if a then knock (moved a x (moved b y q)) else moved a x (moved b y q)) = moved a (knock x) (moved b y q) ∧
      (if b then knock (moved a x (moved b y q)) else moved a x (moved b y q)) = moved a x (moved b (knock y) q) := by decide
  induction h with
  | nil => exact (by decide : ∀ (a b : Bool) (q : Stand), q = moved a rest (moved b rest q)) a b _
  | cons c h ih =>
    cases c
    · rw [w.you_step, ih]; exact (k a b _ _ _).2
    · rw [w.I_step, ih]; exact (k a b _ _ _).1

variable {G : Type} [AddCommGroup G]

variable {V₀ V₁ : Type} [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]

omit [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁] in
theorem of_rings (J : Family V₀ → Family V₁ → G) (A : OfRingsThatAreSomebodys J) : OfRingsRead J := by
  intro k l
  obtain ⟨n, a, b, z, φ, w, e⟩ := A k l
  refine ⟨n, φ, fun i x y => moved (a i) x (moved (b i) y (z i [])), fun i => ?_, fun x y => ?_⟩
  · have s : ∀ (a b : Bool) (x y q : Stand), (moved a (knock x) (moved b y q) = moved a x (moved b y q) ∨
        moved a (knock x) (moved b y q) = knock (moved a x (moved b y q))) ∧ (moved a x (moved b (knock y) q) = moved a x (moved b y q) ∨
        moved a x (moved b (knock y) q) = knock (moved a x (moved b y q))) := by decide
    exact ⟨fun x y => (s _ _ x y _).1, fun x y => (s _ _ x y _).2⟩
  · have := e (go (x, y))
    rw [reach] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [it_goes_by_the_two (w i), reach]

/-- **2. P10 from "whose ring is it" and additivity.** -/
theorem P10_from_whose_ring (t₂ : ∀ g : G, g + g = 0 → g = 0) (J : Family V₀ → Family V₁ → G) (C : ReadsEach J) (A : OfRingsThatAreSomebodys J) :
    (∀ s t, J s t = ∑ k, ∑ l, ((number s k * number t l).re • J {(k, rest)} {(l, rest)} +
      (number s k * number t l).im • J {(k, (true, false))} {(l, rest)})) ∧
    ∀ s t, J (stepped s) t = J s (stepped t) ∧ J (stepped s) (stepped t) = -J s t :=
  ⟨read_off_the_pairs t₂ J C (of_rings J A), the_same_turn t₂ J C (of_rings J A)⟩

/-- **3. Why: a ring that is not mine is as it was after I have taken two steps,** and one that is mine is turned right over. So of what two
hold, which my two steps turn right over, a ring that is not mine is no part. -/
theorem two_steps_of_mine {a b : Bool} {z : Hist → Stand} (w : Whose a b z) (h : Hist) :
    z (true :: true :: h) = if a then reverse (z h) else z h := by
  rw [w.I_step, w.I_step]; cases a
  · rfl
  · exact (by decide : ∀ q : Stand, knock (knock q) = reverse q) _

/-- **4. "And that does not change" is needed.** In the five rings each takes the one's step or stays, but which of them stay is chosen afresh:
the first stays at the other's first step and not at its second. -/
theorem the_five_are_nobodys_for_long : ¬ ∃ b : Bool, ∀ h, (five (false :: h)).1 = if b then knock (five h).1 else (five h).1 := by
  rintro ⟨b, e⟩
  have p := e []; have q := e [false]
  revert p q; cases b <;> decide

end APFSib.WhoseRing

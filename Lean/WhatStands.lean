/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import NothingLeftOut
import DrawnWhole
import OneOfTwo
import AsNearAsYouLike

/-!
# The theorems about the occupant

This file states in full what has been proved about an occupant of the foundation, and it proves each statement by the
name of the theorem in another file. The assumption about the occupant is `AsWritten` in `TheFoundation.lean`. No
theorem of this file has any other premise about the world.

**The form of the statements.** In most of them there is a finite list of courses, and the conclusion holds for every
occupant of the foundation that performs the courses of the list again and again. `Fair L` states that each course of the
list is proper and has a nonzero total. By the first theorem there is such an occupant for every such list. The list
depends on the statement, for example on the run or on the distance. No single occupant is shown to perform all
courses.

The theorems of Paper 50 that concern the calculus and the drawing alone, and that say nothing about an occupant, are not
repeated here.
-/

set_option autoImplicit false

open Matrix Complex Filter Topology

namespace WhatStands
open Paper50 Paper50.InMarks
open Paper50.OneDrawing (ids)
open Minimal.Stages.Own (Asking shares NotAll allOf kept Doing NothingLost OnlyWhatItShows)
open Minimal.Stages.Own.Two (secondOf toFirst toSecond byFirst askSecond)
open Classical

variable {n m a b : ℕ} {T Γ : Type} [DecidableEq T] [Fintype T] [DecidableEq Γ] [Fintype Γ]

/-! ## The occupant -/

/-- **Existence.** For every finite list of proper courses with a nonzero total there is an occupant of the foundation
that performs them all again and again. -/
theorem there_can_be_one (L : List (Σ n, Course n)) (f : Fair L) (ne : L ≠ []) :
    ∃ O : Occupant, AsWritten O ∧ ∀ p ∈ L, O.Again p.2 := by
  obtain ⟨O, W, A, -⟩ := there_can_be_one_always L f ne
  exact ⟨O, W, A⟩

/-- **Relative frequencies exist.** An occupant has exactly one relative frequency for each answer of a course that it
performs again and again. This uses only that it is finite and follows one rule. -/
theorem how_often_exists (O : Occupant) (p : Course n) (i : ℕ) (again : O.Again p) : ∃! r, O.Comes p i r :=
  one_how_often O p i again

/-- **The relative frequency of an answer does not depend on what is done and asked later.** -/
theorem whatever_is_asked_later {O : Occupant} (W : AsWritten O) {m m' : ℕ} (b : Course n) (q : Course m) (q' : Course m')
    (h : Later b q) (h' : Later b q') (p : Proper q) (p' : Proper q') (again : O.Again q) (again' : O.Again q') :
    ∀ i ∈ ids (act b), ∀ r, O.Comes q i r → O.Comes q' i r :=
  whatever_is_asked_later_always W b q q' h h' p p' again again'

/-! ## Where the system is found (Theorem 14 of Paper 50) -/

/-- **What happens among the other places makes no difference here,** in the three cases of Definition S17. -/
theorem the_other_places (k : Case) {M : Moments n} {c : Fin n} {M' : Moments m} {c' : Fin m} (el : Elsewhere k M c M' c')
    (h : M.amplitude ≠ 0) (h' : M'.amplitude ≠ 0) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) →
      O.Again (whole Fin.val M) → O.Again (whole Fin.val M') →
      ∀ r, O.Comes (whole Fin.val M) c.val r → O.Comes (whole Fin.val M') c'.val r := by
  obtain ⟨L, f, l⟩ := Paper50.InMarks.the_other_places k el h h'
  exact ⟨L, f, fun O W => l O (as_written_gives_the_page W)⟩

/-- **Born's rule for the position.** After the run `M` it is asked whether the system is at `c`, and anything may be
done and asked afterwards. The relative frequency of yes is the squared modulus of the amplitude at `c` divided by the
sum over all strips. -/
theorem born_for_where (M : Moments n) (h : M.amplitude ≠ 0) (i : ℕ) (c : Fin n) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) →
      ∀ {m : ℕ} (q : Course m), Later ((Course.run M).ask i c) q → Proper q → O.Again q →
        O.Comes q i (‖M.amplitude c‖ ^ 2 / ∑ b, ‖M.amplitude b‖ ^ 2) := by
  obtain ⟨L, f, l⟩ := where_it_is M h i c
  exact ⟨L, f, fun O W => l O (as_written_gives_the_page W)⟩

/-- **The same for finitely many runs at once, at every strip.** `shares x c` is the Born share of `c`. -/
theorem born_for_finitely_many_runs (K : List (Σ n, Moments n)) (live : ∀ k ∈ K, NotAll k.2) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) →
      ∀ k ∈ K, O.Again (whole Fin.val k.2) ∧ ∀ c, rate O (whole Fin.val k.2) c.val = shares k.2 c :=
  all_at_once K live

/-! ## One of two systems (Theorem 11) -/

/-- **A lossless operation on one of two systems does not change the relative frequencies of the other,** also if an
operation acts on the other one. -/
theorem one_of_two {F : List (Doing a)} (hF : NothingLost F) {K : List (Doing b)} (hK : NothingLost K) (y : Moments (a * b)) (h : NotAll y) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → ∀ j : Fin b, ∃ r r' : ℝ,
      FoundAmong O (whole Fin.val y) (fun s => secondOf s = j) r ∧
      FoundAmong O (whole Fin.val (allOf (F.map (toFirst b)) y)) (fun s => secondOf s = j) r ∧
      FoundAmong O (whole Fin.val (allOf (K.map (toSecond a)) y)) (fun s => secondOf s = j) r' ∧
      FoundAmong O (whole Fin.val (allOf (K.map (toSecond a)) (allOf (F.map (toFirst b)) y))) (fun s => secondOf s = j) r' ∧
      FoundAmong O (whole Fin.val (allOf (F.map (toFirst b)) (allOf (K.map (toSecond a)) y))) (fun s => secondOf s = j) r' :=
  whoever_is_done_to hF hK y h

/-- **A question to one of two systems, whose answer is not used, does not change the relative frequencies of the
other,** if the question determines only what it shows. -/
theorem one_of_two_is_asked (γ : Fin a → Γ) (K : List (Doing b)) (hK : NothingLost K) (ans : Fin b → T) (A : Asking (a * b) m (Γ × T))
    (only : OnlyWhatItShows shares shares (byFirst b γ) A (askSecond a K hK ans)) (x : Moments (a * b)) (h : NotAll x) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → ∀ t, ∃ r : ℝ,
        FoundAmong O (put (askSecond a K hK ans) x) (fun s => (askSecond a K hK ans).answer s = t) r ∧
        FoundAmong O (put A x) (fun s => (A.answer s).2 = t) r :=
  asked_and_not_told γ K hK ans A only x h

/-! ## Every question (Theorem 16) -/

/-- **Every question is a quantum measurement.** The matrices do not depend on the run. -/
theorem every_question (A : Asking n m T) : ∃ (B : T → Matrix (Fin n) (Fin n) ℂ) (c : ℝ), ∑ o, (B o)ᴴ * B o = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
    ∀ x : Moments n, NotAll x → ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) →
      ∀ o, FoundAmong O (put A x) (fun s => A.answer s = o)
        ((star x.amplitude ⬝ᵥ ((B o)ᴴ * B o) *ᵥ x.amplitude).re / ∑ o, (star x.amplitude ⬝ᵥ ((B o)ᴴ * B o) *ᵥ x.amplitude).re) :=
  quantum_form A

/-- **No question identifies more.** One of finitely many runs on `n` strips is performed, and a question is put in
order to identify it. The relative frequencies of the correct identification, added over all runs, are at most `n`. -/
theorem no_question_tells_more (A : Asking n m T) {D : Type} [Fintype D] [DecidableEq D] (run : D → Moments n) (there : ∀ d, NotAll (run d)) (guess : T → D) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → ∃ r : D → ℝ,
      (∀ d, FoundAmong O (put A (run d)) (fun s => guess (A.answer s) = d) (r d)) ∧ ∑ d, r d ≤ n :=
  no_question_does_better A run there guess

/-! ## The state after an answer (Theorem 17) -/

/-- **Lüders' rule, for a pair of answers obtained from one question.** For every grouping and every later question
there is one question, the same for every run, that gives the pair of answers. The first answer has the frequency
`r₁`, as if it were asked alone. If the first answer can occur, the second has the frequency `r₂` after a run that has
only the settings of the group. The pair has the frequency `r₁ * r₂`. For every ideal question see
`after_every_ideal_question` in `OneOfTwo.lean`. -/
theorem after_an_answer [Inhabited Γ] [Inhabited T] {m' : ℕ} (grp : Fin n → Γ) (later : Asking n m' T) :
    ∃ (k : ℕ) (A : Asking n (k + k) (Γ × T)), ∀ x : Moments n, NotAll x → ∃ L : List (Σ n, Course n), Fair L ∧
      ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → ∀ g t, ∃ r₁ r₂ : ℝ,
        r₁ = (∑ a with grp a = g, normSq (x.amplitude a)) / ∑ a, normSq (x.amplitude a) ∧
        FoundAmong O (whole Fin.val x) (fun a => grp a = g) r₁ ∧
        (NotAll (kept grp g x) → FoundAmong O (put later (kept grp g x)) (fun s => later.answer s = t) r₂) ∧
        FoundAmong O (put A x) (fun s => A.answer s = (g, t)) (r₁ * r₂) :=
  a_second_answer grp later

/-! ## Successive answers -/

/-- **Any number of successive answers, to arbitrary accuracy.** The course is proper and has a nonzero total. There
is no condition on the operations between the questions except that they are lossless. -/
theorem answers_in_a_row (p : Course n) (pp : Proper p) (l : Left p) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ q ∈ L, O.Again q.2) → O.Again p ∧
      ∀ Y ∈ (ids (act p)).powerset, ∃ r : ℝ, PageIs O p (fun Z => Z = Y) r ∧ |r - amount (draw (act p)) Y / total (act p)| ≤ ε :=
  as_near_as_you_like p pp l ε ε0

/-- **A page does not occur where its amplitude is zero.** If the ways of the page `Y` cancel at the strip `c`, the
occupant never has the page `Y` together with the answer yes at `c`. -/
theorem never_where_nothing_is_left (b : Course n) {k : ℕ} {Y : Finset ℕ} (o : Ok b k Y) (c : Fin n) (gone : tally (draw (act b)) Y c = 0) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ q ∈ L, O.Again q.2) → O.Again (b.ask k c) ∧
      ∀ x, O.Does (b.ask k c) x → O.page x ≠ insert k Y :=
  not_once b o c gone

/-- **In general the accuracy cannot be replaced by exactness.** In the example `asked_twice`, with two successive
answers, no finite list determines the value exactly. -/
theorem and_not_exactly (L : List (Σ n, Course n)) (f : Fair L) (ε : ℝ) (ε0 : 0 < ε) : ∃ O : Occupant, AsWritten O ∧
    (∀ p ∈ L, O.Again p.2) ∧ O.Again asked_twice ∧
    amount (draw (act asked_twice)) {1, 0} / total (act asked_twice) = 1 / 4 ∧
    ∃ r : ℝ, PageIs O asked_twice (fun Y => Y = {1, 0}) r ∧ r ≠ 1 / 4 ∧ |r - 1 / 4| < ε :=
  no_finite_list_fixes_it L f ε ε0

/-! ## The meaning of "everything" -/

/-- **The reading of "everything" is needed.** If only every state and every answer occurs, the squares do not follow.
In the example a strip whose Born share is one fifth has the relative frequency one half. -/
theorem the_word_is_needed : ∃ (L : List (Σ n, Course n)) (O : Occupant), Fair L ∧ Drawn O ∧ (∀ p ∈ L, O.Again p.2) ∧
    (∀ x T, ∃ s, T ≤ s ∧ at_time O.step O.start s = x) ∧
    (∀ {n : ℕ} (p : Course n), O.Again p → ∀ Y, amount (draw (act p)) Y ≠ 0 → ∃ x, O.Does p x ∧ O.page x = Y) ∧
    ¬ EveryPair O ∧ O.Comes (whole Fin.val oneAndTwo) 0 (1 / 2) ∧ ‖oneAndTwo.amplitude 0‖ ^ 2 / ∑ b, ‖oneAndTwo.amplitude b‖ ^ 2 = 1 / 5 :=
  Paper50.InMarks.the_word_is_needed

end WhatStands

#print axioms WhatStands.there_can_be_one
#print axioms WhatStands.how_often_exists
#print axioms WhatStands.whatever_is_asked_later
#print axioms WhatStands.the_other_places
#print axioms WhatStands.born_for_where
#print axioms WhatStands.born_for_finitely_many_runs
#print axioms WhatStands.one_of_two
#print axioms WhatStands.one_of_two_is_asked
#print axioms WhatStands.every_question
#print axioms WhatStands.no_question_tells_more
#print axioms WhatStands.after_an_answer
#print axioms WhatStands.answers_in_a_row
#print axioms WhatStands.and_not_exactly
#print axioms WhatStands.the_word_is_needed

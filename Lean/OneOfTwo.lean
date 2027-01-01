/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import QuestionsAndStates
import NoTraces
import ForEveryNumber

/-!
# Two systems, ideal questions, and a beam splitter traversed twice

Two systems with `a` and `b` strips are described as one system with a strip for each pair. The theorems of this file
are those of Paper 50 with the numbers given below, proved for an occupant of the foundation.

* `whoever_is_done_to` (Theorem 11(a)): a lossless operation on one of two systems does not change the relative
  frequencies of the other.
* `asked_and_not_told` (Theorem 11(b)): a question to one system, whose answer is not used, does not change them either,
  if the question determines only what it shows. Such questions exist (`there_is_one_that_settles_only_what_it_shows`).
* `no_question_does_better` (Theorem 16(b)): among any number of runs on `n` strips, no question identifies more than `n`
  correctly in total.
* `after_every_ideal_question` (Theorem 17(b)): Lüders' rule, for every question that gives the pair of answers and whose
  first answer determines only what it shows.
* `it_is_back_every_time` (Theorem 15): a system that passes a balanced beam splitter and then passes it in reverse is
  found at its starting strip every time.
-/

set_option autoImplicit false

section
open Matrix Complex Filter Topology

namespace Paper50.InMarks
open Minimal.Stages.Own (NotAll allOf shares Doing NothingLost)
open Minimal.Stages.Own.Two (two secondOf second_two all_pairs toFirst atSecond still_there first_loses_nothing)
open Classical

/-- The share of a strip of the second system is a sum over the pairs that contain it. -/
theorem at_second {a b : ℕ} (x : Moments (a * b)) (j : Fin b) : atSecond shares x j = ∑ s with secondOf s = j, shares x s := by
  rw [Finset.sum_filter, all_pairs]
  simp only [second_two]
  rw [Finset.sum_eq_single j (fun k _ h => by simp [h]) (by simp)]
  simp [atSecond]

end Paper50.InMarks
end

section
open Matrix Complex Filter Topology

namespace Paper50.InMarks
open Minimal.Stages.Own (Asking withSpare shares NotAll allOf Doing NothingLost OnlyWhatItShows)
open Minimal.Stages.Own.Two (two secondOf toFirst toSecond atSecond still_there first_loses_nothing second_loses_nothing byFirst askSecond)
open Minimal.Stages.Own.Two.Traces (NoTrace the_squares_leave_none)
open Classical

variable {n m a b : ℕ}

/-- The relative frequency at a strip of the second system, from the relative frequencies of the pairs. -/
theorem found_at_the_other {O : Occupant} (W : AsWritten O) {y : Moments (a * b)}
    (h : O.Again (whole Fin.val y) ∧ ∀ c, rate O (whole Fin.val y) c.val = shares y c) (j : Fin b) :
    FoundAmong O (whole Fin.val y) (fun s => secondOf s = j) (atSecond shares y j) := by
  have := the_parts_add W y h.1 fun s => secondOf s = j
  rw [Finset.sum_congr rfl fun c _ => h.2 c] at this
  convert this using 1
  refine (at_second y j).trans ?_
  congr!

/-- **Theorem 11(a).** The operation `F` acts on the first system and `K` on the second. -/
theorem whoever_is_done_to {F : List (Doing a)} (hF : NothingLost F) {K : List (Doing b)} (hK : NothingLost K) (y : Moments (a * b)) (h : NotAll y) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → ∀ j : Fin b, ∃ r r' : ℝ,
      FoundAmong O (whole Fin.val y) (fun s => secondOf s = j) r ∧
      FoundAmong O (whole Fin.val (allOf (F.map (toFirst b)) y)) (fun s => secondOf s = j) r ∧
      FoundAmong O (whole Fin.val (allOf (K.map (toSecond a)) y)) (fun s => secondOf s = j) r' ∧
      FoundAmong O (whole Fin.val (allOf (K.map (toSecond a)) (allOf (F.map (toFirst b)) y))) (fun s => secondOf s = j) r' ∧
      FoundAmong O (whole Fin.val (allOf (F.map (toFirst b)) (allOf (K.map (toSecond a)) y))) (fun s => secondOf s = j) r' := by
  have lF := first_loses_nothing (b := b) hF
  have lK := second_loses_nothing (a := a) hK
  have h1 := still_there lF h
  have h2 := still_there lK h
  have h3 := still_there lK h1
  have h4 := still_there lF h2
  obtain ⟨L, f, l⟩ := all_at_once [⟨a * b, y⟩, ⟨a * b, allOf (F.map (toFirst b)) y⟩, ⟨a * b, allOf (K.map (toSecond a)) y⟩,
      ⟨a * b, allOf (K.map (toSecond a)) (allOf (F.map (toFirst b)) y)⟩, ⟨a * b, allOf (F.map (toFirst b)) (allOf (K.map (toSecond a)) y)⟩] (by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    exacts [h, h1, h2, h3, h4])
  refine ⟨L, f, fun O W P j => ⟨atSecond shares y j, atSecond shares (allOf (K.map (toSecond a)) y) j, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact found_at_the_other W (l O W P ⟨a * b, y⟩ (.head _)) j
  all_goals obtain ⟨e1, e2, e3⟩ := the_squares_leave_none.not_noticed_at_the_other hF hK h j
  · rw [← e1]; exact found_at_the_other W (l O W P ⟨a * b, _⟩ (.tail _ (.head _))) j
  · exact found_at_the_other W (l O W P ⟨a * b, _⟩ (.tail _ (.tail _ (.head _)))) j
  · rw [← e2]; exact found_at_the_other W (l O W P ⟨a * b, _⟩ (.tail _ (.tail _ (.tail _ (.head _))))) j
  · rw [← e3]; exact found_at_the_other W (l O W P ⟨a * b, _⟩ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) j

variable {T Γ : Type} [DecidableEq T] [Fintype T] [DecidableEq Γ] [Fintype Γ]

omit [DecidableEq T] [Fintype T] in

/-- After a question, the relative frequency with which the system is found at a strip of a given group. -/
theorem every_group (A : Asking n m T) (x : Moments n) (h : NotAll x) : ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O →
    (∀ p ∈ L, O.Again p.2) → ∀ J : Fin (n + m) → Prop, FoundAmong O (put A x) J (∑ s with J s, shares (allOf A.doings (withSpare m x)) s) := by
  obtain ⟨L, f, l⟩ := every_strip (allOf A.doings (withSpare m x)) (still_there A.lossless (spare_live h m))
  refine ⟨L, f, fun O W P J => (found_same (put_is A x h).2 _ _).2 ?_⟩
  have := the_parts_add W _ (l O W P).1 J
  rw [Finset.sum_congr rfl fun c _ => (l O W P).2 c] at this
  exact this

/-- **Theorem 11(b).** The first system is asked to which group `γ` its strip belongs. An operation acts on the second
system, and it is asked as well. Let `A` be any question that gives the pair of answers and whose first answer
determines only what it shows (the ideal question of Definition S19). Summed over the answers of the first system, the
answers of the second have the same relative frequencies as if the first had not been asked. -/
theorem asked_and_not_told (γ : Fin a → Γ) (K : List (Doing b)) (hK : NothingLost K) (ans : Fin b → T) (A : Asking (a * b) m (Γ × T))
    (only : OnlyWhatItShows shares shares (byFirst b γ) A (askSecond a K hK ans)) (x : Moments (a * b)) (h : NotAll x) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → ∀ t, ∃ r : ℝ,
        FoundAmong O (put (askSecond a K hK ans) x) (fun s => (askSecond a K hK ans).answer s = t) r ∧
        FoundAmong O (put A x) (fun s => (A.answer s).2 = t) r := by
  obtain ⟨L1, f1, l1⟩ := every_answer (askSecond a K hK ans) x h
  obtain ⟨L2, f2, l2⟩ := every_group A x h
  refine ⟨L1 ++ L2, fun p hp => (List.mem_append.1 hp).elim (f1 p) (f2 p), fun O W P t => ⟨_, (l1 O W fun p hp => P p (List.mem_append_left _ hp)).2 t, ?_⟩⟩
  have e := the_squares_leave_none.as_if_nobody_had_asked γ K hK ans only h t
  have g := l2 O W (fun p hp => P p (List.mem_append_right _ hp)) fun s => (A.answer s).2 = t
  rw [← e]
  convert g using 1
  unfold Asking.share
  have k := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun s => (A.answer s).2 = t) (t := Finset.univ) (g := fun s => (A.answer s).1)
    (fun _ _ => Finset.mem_univ _) (shares (allOf A.doings (withSpare m x)))
  refine Eq.trans (Finset.sum_congr rfl fun g _ => Finset.sum_congr ?_ fun _ _ => rfl) (k.trans (by congr!))
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
  exact and_comm

/-- Such a question always exists. -/
theorem there_is_one_that_settles_only_what_it_shows [Inhabited Γ] [Inhabited T] (γ : Fin a → Γ) (K : List (Doing b)) (hK : NothingLost K) (ans : Fin b → T) :
    ∃ (k : ℕ) (A : Asking (a * b) (k + k) (Γ × T)), OnlyWhatItShows shares shares (byFirst b γ) A (askSecond a K hK ans) := by
  obtain ⟨k, A, only⟩ := NoTrace.there_is_such_a_pair (byFirst b γ) (askSecond a K hK ans)
  exact ⟨k, A, only _ the_squares_leave_none⟩

/-- **Theorem 16(b).** One of `D` runs is performed, a question is put, and one of the runs is named. The relative
frequencies of the correct names, added over all runs, are at most `n`. -/
theorem no_question_does_better (A : Asking n m T) {D : Type} [Fintype D] [DecidableEq D] (run : D → Moments n) (there : ∀ d, NotAll (run d)) (guess : T → D) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → ∃ r : D → ℝ,
      (∀ d, FoundAmong O (put A (run d)) (fun s => guess (A.answer s) = d) (r d)) ∧ ∑ d, r d ≤ n := by
  choose L f l using fun d => every_group A (run d) (there d)
  refine ⟨Finset.univ.toList.flatMap L, fun p hp => ?_, fun O W P => ⟨_, fun d => l d O W (fun p hp => P p (List.mem_flatMap.2 ⟨d, by simp, hp⟩)) _, ?_⟩⟩
  · obtain ⟨d, -, hd⟩ := List.mem_flatMap.1 hp; exact f d p hd
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_)) (the_squares_leave_none.no_question_does_better A run there guess)
  unfold Asking.share
  have k := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun s => guess (A.answer s) = d) (t := Finset.univ.filter fun o => guess o = d) (g := A.answer)
    (fun s hs => by simpa using hs) (shares (allOf A.doings (withSpare m (run d))))
  refine Eq.trans (Eq.trans (by congr!) k.symm) (Finset.sum_congr (by congr!) fun o ho => Finset.sum_congr ?_ fun _ _ => rfl)
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
  exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact ho, h⟩⟩

end Paper50.InMarks
end

section
open Matrix Complex Filter Topology

namespace Paper50.InMarks
open Minimal.Stages.Own (Asking withSpare shares NotAll allOf amp onlyAt kept OnlyWhatItShows)
open Minimal.Stages.Own.Two.Traces (the_squares_leave_none)
open Classical

variable {n m m' : ℕ} {T Γ : Type} [DecidableEq T] [Fintype T] [DecidableEq Γ] [Fintype Γ]

/-- **Theorem 17(b): the state after an answer, for every ideal question.** `A` gives the pair of answers, and the
first determines only what it shows. The first answer occurs as often as if it were asked alone (`r₁`). The pair
occurs with the frequency `r₁ * r₂`, where `r₂` is the frequency of the later answer after a run that has only the
settings of the group. -/
theorem after_every_ideal_question {grp : Fin n → Γ} {A : Asking n m (Γ × T)} {later : Asking n m' T} (only : OnlyWhatItShows shares shares grp A later)
    (x : Moments n) (h : NotAll x) : ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → ∀ g, ∃ r₁ : ℝ,
      r₁ = (∑ a with grp a = g, normSq (x.amplitude a)) / ∑ a, normSq (x.amplitude a) ∧
      FoundAmong O (whole Fin.val x) (fun a => grp a = g) r₁ ∧ FoundAmong O (put A x) (fun s => (A.answer s).1 = g) r₁ ∧
      ∀ t, ∃ r₂ : ℝ, (NotAll (kept grp g x) → FoundAmong O (put later (kept grp g x)) (fun s => later.answer s = t) r₂) ∧
        FoundAmong O (put A x) (fun s => A.answer s = (g, t)) (r₁ * r₂) := by
  obtain ⟨L1, f1, l1⟩ := every_strip x h
  obtain ⟨L2, f2, l2⟩ := every_group A x h
  have later' : ∀ g, ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → NotAll (kept grp g x) →
      ∀ t, FoundAmong O (put later (kept grp g x)) (fun s => later.answer s = t) (later.share shares (kept grp g x) t) := fun g => by
    by_cases q : NotAll (kept grp g x)
    · obtain ⟨L, f, l⟩ := every_answer later _ q
      exact ⟨L, f, fun O W P _ t => (l O W P).2 t⟩
    · exact ⟨[], fun _ h => absurd h (by simp), fun _ _ _ h => absurd h q⟩
  choose L3 f3 l3 using later'
  refine ⟨L1 ++ (L2 ++ Finset.univ.toList.flatMap L3), fun p hp => ?_, fun O W P g => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact f1 p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact f2 p hp
    obtain ⟨g, -, hg⟩ := List.mem_flatMap.1 hp; exact f3 g p hg
  have a1 := l1 O W fun p hp => P p (List.mem_append_left _ hp)
  have a2 := l2 O W fun p hp => P p (List.mem_append_right _ (List.mem_append_left _ hp))
  have a3 := l3 g O W fun p hp => P p (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, by simp, hp⟩)))
  obtain ⟨s1, s2⟩ := the_squares_leave_none.what_is_left_by_a_yes only h g
  have sq : (∑ a, normSq (onlyAt grp g (amp x) a)) = ∑ a with grp a = g, normSq (x.amplitude a) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ => ?_
    by_cases e : grp a = g
    · simp [onlyAt, e]; rfl
    · simp [onlyAt, e]
  have tot : (∑ a, normSq (amp x a)) = ∑ a, normSq (x.amplitude a) := rfl
  rw [sq, tot] at s1
  refine ⟨_, rfl, ?_, ?_, fun t => ⟨later.share shares (kept grp g x) t, fun q => a3 q t, ?_⟩⟩
  · have := the_parts_add W x a1.1 fun a => grp a = g
    rw [Finset.sum_congr rfl fun c _ => a1.2 c] at this
    have e : (∑ a with grp a = g, normSq (x.amplitude a)) / ∑ a, normSq (x.amplitude a) = ∑ c with grp c = g, shares x c := by
      rw [Finset.sum_div]; rfl
    rw [e]; convert this
  · rw [← s1]
    convert a2 (fun s => (A.answer s).1 = g) using 1
    unfold Asking.share
    have k := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun s => (A.answer s).1 = g) (t := Finset.univ) (g := fun s => (A.answer s).2)
      (fun _ _ => Finset.mem_univ _) (shares (allOf A.doings (withSpare m x)))
    refine Eq.trans (Finset.sum_congr rfl fun t _ => Finset.sum_congr ?_ fun _ _ => rfl) (k.trans (by congr!))
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
  · have e := s2 t
    rw [sq, tot] at e
    rw [← e]
    convert a2 (fun s => A.answer s = (g, t)) using 1
    unfold Asking.share; congr!

end Paper50.InMarks
end

section
open Matrix Complex Filter Topology

namespace Paper50.InMarks
open Minimal.Stages.Own (shares NotAll)
open Minimal.Stages.Own.Two

/-- **The system is found at its starting strip every time.** -/
theorem it_is_back_every_time {m : ℕ} {d e : Fin m} (de : d ≠ e) : ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) →
    O.Again (whole Fin.val (Nearly.thereAndBack d e)) ∧ O.Comes (whole Fin.val (Nearly.thereAndBack d e)) d.val 1 := by
  have one : shares (Nearly.thereAndBack d e) d = 1 := by
    have h := (Back.a_part_only de 1).1
    unfold Back.partly at h
    norm_num at h
    exact h
  obtain ⟨L, f, l⟩ := every_strip (Nearly.thereAndBack d e) (Nearly.back_left d e)
  refine ⟨L, f, fun O W P => ⟨(l O W P).1, ?_⟩⟩
  have := comes_rate (O := O) (whole Fin.val (Nearly.thereAndBack d e)) d.val (l O W P).1
  rwa [(l O W P).2 d, one] at this

end Paper50.InMarks
end

open Paper50.InMarks in
#print axioms whoever_is_done_to
open Paper50.InMarks in
#print axioms asked_and_not_told
open Paper50.InMarks in
#print axioms there_is_one_that_settles_only_what_it_shows
open Paper50.InMarks in
#print axioms no_question_does_better
open Paper50.InMarks in
#print axioms after_every_ideal_question
open Paper50.InMarks in
#print axioms it_is_back_every_time

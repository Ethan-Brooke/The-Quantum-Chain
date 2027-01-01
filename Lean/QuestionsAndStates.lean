/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import ThePageAsWritten
import EveryQuestion
import WhatAYesLeaves

/-!
# Every question, and the state after an answer

A question in the sense of Paper 50 (Definition S18) is put in three steps. Further strips are added, a lossless
operation acts on all of them, and a question is put at every strip. The strips are grouped by the answer that they
indicate. Such a question is itself a run asked at each strip, and therefore Born's rule for the position applies to it.

Theorems S52 and S53 of Paper 50 assume that a run leaves no trace. Here the same conclusions are proved for an occupant
of the foundation, without this assumption. Each theorem has the same form: there is a finite list of courses, and every
occupant of the foundation that performs them again and again has the stated relative frequencies.

* `every_strip`, `all_at_once`: the relative frequency at every strip, for one run and for finitely many runs.
* `every_answer`: the relative frequency of each answer of a question.
* `quantum_form`: every question has the form of a quantum measurement, with matrices that do not depend on the run
  (Theorem S52).
* `a_second_answer`: Lüders' rule (Theorem S53).
-/

set_option autoImplicit false

section
open Matrix Complex

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several One ids several_run)

variable {n : ℕ}

theorem one_several {p q : Act n} (h : One p q) : ∀ S : CoherentSum n, One (several p S) (several q S)
  | [] => .refl _
  | [u] => One.way h u
  | u :: v :: S => .beside (One.way h u) (one_several h (v :: S))

end Paper50.InMarks
end

section
open Matrix Complex Filter Topology

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several One ids asks several_run)
open Minimal.Stages.Own (Asking withSpare shares comesTo NotAll amp onlyAt kept)
open Minimal.Stages.Own (allOf the_pair in_all_at amp_kept size_pos not_all)
open Minimal.Stages.Own.Two (still_there)
open Classical

variable {n m : ℕ}

/-- Among the times at which the occupant performs `p`, the fraction at which the system is found at a strip with the
property `J` tends to `r`. -/
def FoundAmong (O : Occupant) (p : Course n) (J : Fin n → Prop) (r : ℝ) : Prop :=
  Tendsto (fun T : ℕ => (moments O.step O.start (fun x => decide (O.Does p x ∧ ∃ c : Fin n, J c ∧ c.val ∈ O.page x)) T : ℝ) /
    moments O.step O.start (fun x => decide (O.Does p x)) T) atTop (𝓝 r)

theorem found_same {O : Occupant} {p q : Course n} (h : SameDrawing (act p) (act q)) (J : Fin n → Prop) (r : ℝ) :
    FoundAmong O p J r ↔ FoundAmong O q J r := by unfold FoundAmong; rw [does_same h]

/-- The system is found at one strip at a time. The relative frequencies of the strips of a group therefore add. -/
theorem the_parts_add {O : Occupant} (W : AsWritten O) (M : Moments n) (a : O.Again (whole Fin.val M)) (J : Fin n → Prop) :
    FoundAmong O (whole Fin.val M) J (∑ c with J c, rate O (whole Fin.val M) c.val) := by
  have t := tendsto_finsetSum (Finset.univ.filter J) fun (c : Fin n) _ => comes_rate (whole Fin.val M) c.val a
  refine Tendsto.congr (fun T => ?_) t
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  unfold moments
  rw [← Finset.card_biUnion]
  · congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨c, hc, hu, d, h⟩; exact ⟨hu, d, c, hc, h⟩
    · rintro ⟨hu, d, c, hc, h⟩; exact ⟨c, hc, hu, d, h⟩
  · intro c _ d _ cd
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu hv
    simp only [Finset.mem_filter, decide_eq_true_eq] at hu hv
    obtain ⟨s, e, -⟩ := found_where_it_has_been W M hu.2.1
    rw [e, Finset.mem_singleton] at hu hv
    exact cd (Fin.ext (hu.2.2.trans hv.2.2.symm))

/-- **Born's rule at every strip of a run.** -/
theorem every_strip (M : Moments n) (h : NotAll M) : ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O →
    (∀ p ∈ L, O.Again p.2) → O.Again (whole Fin.val M) ∧ ∀ c : Fin n, rate O (whole Fin.val M) c.val = shares M c := by
  have h' := (Eighth.live M).2 h
  have one : ∀ c : Fin n, ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) →
      rate O (whole Fin.val M) c.val = shares M c := fun c => by
    obtain ⟨L, f, l⟩ := the_square_is_one_of_them M h' c
    refine ⟨L, f, fun O W A => ?_⟩
    have P := as_written_gives_the_page W
    have e := l O (every_pair_gives_the_second_line P.question P.everything) A
    simp only [Finsupp.linearCombination_single, one_smul] at e
    refine e.trans ?_
    simp only [← Complex.normSq_eq_norm_sq]; rfl
  choose L f l using one
  refine ⟨⟨n, whole Fin.val M⟩ :: (List.finRange n).flatMap L, fun p hp => ?_, fun O W A => ⟨A _ List.mem_cons_self, fun c => ?_⟩⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨whole_proper Fin.val_injective M, whole_left Fin.val_injective h'⟩
    · obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 hp; exact f c p hc
  · exact l c O W fun p hp => A p (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, List.mem_finRange c, hp⟩))

/-- **The same for finitely many runs at once.** -/
theorem all_at_once (K : List (Σ n, Moments n)) (live : ∀ k ∈ K, NotAll k.2) : ∃ L : List (Σ n, Course n), Fair L ∧
    ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → ∀ k ∈ K, O.Again (whole Fin.val k.2) ∧ ∀ c, rate O (whole Fin.val k.2) c.val = shares k.2 c := by
  induction K with
  | nil => exact ⟨[], fun _ h => absurd h (by simp), fun _ _ _ _ h => absurd h (by simp)⟩
  | cons k K ih =>
    obtain ⟨L, f, l⟩ := ih fun k h => live k (List.mem_cons_of_mem _ h)
    obtain ⟨L', f', l'⟩ := every_strip k.2 (live k List.mem_cons_self)
    refine ⟨L ++ L', fun p hp => (List.mem_append.1 hp).elim (f p) (f' p), fun O W A j hj => ?_⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact l' O W fun p hp => A p (List.mem_append_right _ hp)
    · exact l O W (fun p hp => A p (List.mem_append_left _ hp)) j hj

/-! ## A question, put step by step -/

/-- The addition of `m` further strips, which carry no way. -/
def spare : ∀ m : ℕ, Course n → Course (n + m)
  | 0, p => p
  | m + 1, p => (spare m p).room (Fin.last (n + m))

theorem spare_proper {p : Course n} (h : Proper p) : ∀ m, Proper (spare m p)
  | 0 => h
  | m + 1 => spare_proper (p := p) h m
theorem spare_is (x : Moments n) : ∀ m, OneDrawing.One (act (spare m (.run x))) (.run (withSpare m x))
  | 0 => by
    have : withSpare 0 x = x := by funext a; exact Fin.append_left x _ a
    rw [this]; exact .refl _
  | m + 1 => by
    have e : (Fin.last (n + m)).insertNth (α := fun _ => List State) [] (withSpare m x) = withSpare (m + 1) x := by
      funext a
      refine Fin.lastCases ?_ (fun j => ?_) a
      · rw [Fin.insertNth_apply_same]; exact (Fin.append_right x (fun _ : Fin (m + 1) => ([] : List State)) (Fin.last m)).symm
      · rw [show Fin.castSucc j = (Fin.last (n + m)).succAbove j by simp, Fin.insertNth_apply_succAbove]
        rw [show (Fin.last (n + m)).succAbove j = Fin.castSucc j by simp]
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · exact (Fin.append_left x _ i).trans (Fin.append_left x (fun _ : Fin (m + 1) => ([] : List State)) i).symm
        · exact (Fin.append_right x (fun _ : Fin m => ([] : List State)) i).trans
            (Fin.append_right x (fun _ : Fin (m + 1) => ([] : List State)) (Fin.castSucc i)).symm
    rw [← e]
    exact (OneDrawing.One.room _ (spare_is x m)).trans (.unvisited _ _)

variable {T Γ : Type}

/-- The operation of a question, written as a coherent sum. -/
noncomputable def waysOf (A : Asking n m T) : CoherentSum (n + m) := (Eighth.sum_of A.doings).choose
theorem waysOf_is (A : Asking n m T) : Eighth.Agree (waysOf A) A.doings := (Eighth.sum_of A.doings).choose_spec

/-- **A question, put:** the run, the further strips, the lossless operation, and a question at every strip. -/
noncomputable def put (A : Asking n m T) (x : Moments n) : Course (n + m) := askEach Fin.val ((spare m (.run x)).ways (waysOf A)) (List.finRange (n + m))

theorem put_is (A : Asking n m T) (x : Moments n) (h : NotAll x) :
    Proper (put A x) ∧ SameDrawing (act (put A x)) (act (whole Fin.val (allOf A.doings (withSpare m x)))) := by
  have k := waysOf_is A
  have free : (waysOf A).NoLoss := (Eighth.loss k).2 A.lossless
  have ne : waysOf A ≠ [] := by
    intro z
    obtain ⟨N, pos, e⟩ := free
    obtain ⟨a, -⟩ := h
    have := congrFun (congrFun e (Fin.castAdd m a)) (Fin.castAdd m a)
    rw [z] at this
    have : (N : ℂ) = 0 := by simpa [CoherentSum.matrix] using this.symm
    exact pos.ne' (by exact_mod_cast this)
  have o : OneDrawing.One (act ((spare m (.run x)).ways (waysOf A))) (act (.run (allOf A.doings (withSpare m x)))) := by
    rw [← k.on]
    exact (one_several (spare_is x m) _).trans (several_run _ ne _)
  have i := (every_rule_is_calculated o).1
  have pp : Proper ((spare m (.run x)).ways (waysOf A)) := ⟨spare_proper (p := .run x) trivial m, ne, free⟩
  exact ⟨proper_each Fin.val_injective _ _ (List.nodup_finRange _) (fun c _ => by rw [i]; exact run_new _ _) pp,
    each_same _ _ (every_rule_is_calculated o)⟩

variable [DecidableEq T] [Fintype T] [DecidableEq Γ] [Fintype Γ]

omit [DecidableEq T] [Fintype T] [DecidableEq Γ] [Fintype Γ] in
theorem spare_live {x : Moments n} (h : NotAll x) (m : ℕ) : NotAll (withSpare m x) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨Fin.castAdd m a, by rw [show withSpare m x (Fin.castAdd m a) = x a from Fin.append_left x _ a]; exact ha⟩

/-- **Each answer of a question occurs as often as the squares say.** -/
theorem every_answer (A : Asking n m T) (x : Moments n) (h : NotAll x) : ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O →
    (∀ p ∈ L, O.Again p.2) → O.Again (put A x) ∧ ∀ o, FoundAmong O (put A x) (fun s => A.answer s = o) (A.share shares x o) := by
  obtain ⟨L, f, l⟩ := every_strip (allOf A.doings (withSpare m x)) (still_there A.lossless (spare_live h m))
  have s := (put_is A x h).2
  refine ⟨L, f, fun O W P => ⟨(again_same s).2 (l O W P).1, fun o => (found_same s _ _).2 ?_⟩⟩
  have := the_parts_add W _ (l O W P).1 fun s => A.answer s = o
  rw [Finset.sum_congr rfl fun c _ => (l O W P).2 c] at this
  convert this using 1
  unfold Asking.share
  congr!

/-- **Every question has the form of a quantum measurement** (Theorem S52). -/
theorem quantum_form (A : Asking n m T) : ∃ (B : T → Matrix (Fin n) (Fin n) ℂ) (c : ℝ), ∑ o, (B o)ᴴ * B o = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
    ∀ x : Moments n, NotAll x → ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) →
      ∀ o, FoundAmong O (put A x) (fun s => A.answer s = o)
        ((star x.amplitude ⬝ᵥ ((B o)ᴴ * B o) *ᵥ x.amplitude).re / ∑ o, (star x.amplitude ⬝ᵥ ((B o)ᴴ * B o) *ᵥ x.amplitude).re) := by
  obtain ⟨B, c, hc, hB⟩ := Minimal.Stages.Own.Two.Traces.the_squares_leave_none.every_question A
  refine ⟨B, c, hc, fun x h => ?_⟩
  obtain ⟨L, f, l⟩ := every_answer A x h
  refine ⟨L, f, fun O W P o => ?_⟩
  have := (l O W P).2 o
  rw [hB x h o] at this
  exact this

/-- **Lüders' rule** (Theorem S53). For every grouping of the strips and every later question there is one question
that gives the pair of answers, for every run. The first answer occurs as often as if it were asked alone (`r₁`). The
pair occurs with the frequency `r₁ * r₂`, where `r₂` is the frequency of the second answer after a run that has only
the settings of the group. -/
theorem a_second_answer [Inhabited Γ] [Inhabited T] {m' : ℕ} (grp : Fin n → Γ) (later : Asking n m' T) :
    ∃ (k : ℕ) (A : Asking n (k + k) (Γ × T)), ∀ x : Moments n, NotAll x → ∃ L : List (Σ n, Course n), Fair L ∧
      ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → ∀ g t, ∃ r₁ r₂ : ℝ,
        r₁ = (∑ a with grp a = g, normSq (x.amplitude a)) / ∑ a, normSq (x.amplitude a) ∧
        FoundAmong O (whole Fin.val x) (fun a => grp a = g) r₁ ∧
        (NotAll (kept grp g x) → FoundAmong O (put later (kept grp g x)) (fun s => later.answer s = t) r₂) ∧
        FoundAmong O (put A x) (fun s => A.answer s = (g, t)) (r₁ * r₂) := by
  obtain ⟨k, A, C, C0, hA⟩ := the_pair grp later
  obtain ⟨N, N0, hN⟩ := in_all_at (Γ := Γ) later
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  refine ⟨k, A, fun x h => ?_⟩
  obtain ⟨L1, f1, l1⟩ := every_strip x h
  obtain ⟨L2, f2, l2⟩ := every_answer A x h
  have later' : ∀ g, ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → NotAll (kept grp g x) →
      ∀ t, FoundAmong O (put later (kept grp g x)) (fun s => later.answer s = t) (later.share shares (kept grp g x) t) := fun g => by
    by_cases q : NotAll (kept grp g x)
    · obtain ⟨L, f, l⟩ := every_answer later _ q
      exact ⟨L, f, fun O W P _ t => (l O W P).2 t⟩
    · exact ⟨[], fun _ h => absurd h (by simp), fun _ _ _ h => absurd h q⟩
  choose L3 f3 l3 using later'
  refine ⟨L1 ++ (L2 ++ Finset.univ.toList.flatMap L3), fun p hp => ?_, fun O W P g t => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact f1 p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact f2 p hp
    obtain ⟨g, -, hg⟩ := List.mem_flatMap.1 hp; exact f3 g p hg
  have a1 := l1 O W fun p hp => P p (List.mem_append_left _ hp)
  have a2 := (l2 O W fun p hp => P p (List.mem_append_right _ (List.mem_append_left _ hp))).2 (g, t)
  have a3 := l3 g O W fun p hp => P p (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, by simp, hp⟩)))
  refine ⟨_, later.share shares (kept grp g x) t, rfl, ?_, fun q => a3 q t, ?_⟩
  · have := the_parts_add W x a1.1 fun a => grp a = g
    rw [Finset.sum_congr rfl fun c _ => a1.2 c] at this
    have e : (∑ a with grp a = g, normSq (x.amplitude a)) / ∑ a, normSq (x.amplitude a) = ∑ c with grp c = g, shares x c := by
      rw [Finset.sum_div]; rfl
    rw [e]; convert this
  · have X := size_pos h
    have sq : ∑ a with grp a = g, normSq (x.amplitude a) = ∑ a, normSq (onlyAt grp g (amp x) a) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ => ?_
      by_cases e : grp a = g
      · simp [onlyAt, e]; rfl
      · simp [onlyAt, e]
    have all : ∑ o, A.weight (amp x) o = C * (N * ∑ a, normSq (amp x a)) := by
      rw [Fintype.sum_prod_type]; simp only [hA, ← Finset.mul_sum, hN, Minimal.Stages.Own.sizes]
    have e : A.share shares x (g, t) = (∑ a with grp a = g, normSq (x.amplitude a)) / (∑ a, normSq (x.amplitude a)) * later.share shares (kept grp g x) t := by
      rw [Minimal.Stages.Own.Two.Traces.share_of_squares, Minimal.Stages.Own.Two.Traces.share_of_squares]
      change A.weight (amp x) (g, t) / (∑ o, A.weight (amp x) o) = _ / (∑ a, normSq (amp x a)) * (later.weight (amp (kept grp g x)) t / ∑ o, later.weight (amp (kept grp g x)) o)
      rw [all, hA, sq, amp_kept, hN]
      by_cases q : NotAll (kept grp g x)
      · have K := size_pos q
        rw [amp_kept] at K
        field_simp
      · have z := not_all q
        rw [amp_kept] at z
        simp [z, Asking.weight_zero]
    rw [← e]; convert a2

end Paper50.InMarks
end

open Paper50.InMarks in
#print axioms all_at_once
open Paper50.InMarks in
#print axioms quantum_form
open Paper50.InMarks in
#print axioms a_second_answer

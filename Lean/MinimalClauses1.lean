/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalFine
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
**The chain's K1, clause by clause, on the minimal page,** with the trials that all the clauses speak of.

"The chain" is the longer formal development The-Quantum-Chain, whose clauses for K1 to K5 are proved here of the minimal page. The names of the clauses are the chain's own. The price of an output is one, and the room is the outputs there are.
Section 1 is K1 as Paper 5 of the wider program (*Quantum Structure from Finite Enforceability*) asks it, with a proof that a score read by classes that span meets it.
-/

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace Minimal.Asked

/-! ## 1. What Paper 5 asks of K1 -/

section

variable {VP VE : Type*} [AddCommGroup VP] [Module ℝ VP] [AddCommGroup VE] [Module ℝ VE]

/-- The ordered pairing is real-bilinear. Stated on a function; no bundled bilinear-map type is imported. -/
def IsBilinear (C : VE → VP → ℝ) : Prop :=
  (∀ e e' p, C (e + e') p = C e p + C e' p) ∧ (∀ (r : ℝ) e p, C (r • e) p = r * C e p) ∧
  (∀ e p p', C e (p + p') = C e p + C e p') ∧ (∀ (r : ℝ) e p, C e (r • p) = r * C e p)

/-- Neither side has a nonzero vector paired to zero with everything (the state after quotienting radicals). -/
def IsNondegenerate (C : VE → VP → ℝ) : Prop :=
  (∀ e, (∀ p, C e p = 0) → e = 0) ∧ (∀ p, (∀ e, C e p = 0) → p = 0)

/-- K1.a, the part that can be typed without constructing the spaces: the pairing reproduces a given ordered score
`s` on the classes of completed terminal tests `E` and completed preparations `P`. -/
def Linearizes {P E : Type*} (s : E → P → ℝ) (prepClass : P → VP) (testClass : E → VE)
    (C : VE → VP → ℝ) : Prop :=
  ∀ e p, C (testClass e) (prepClass p) = s e p

/-- K1.c: the diagonal of the exchanged pairing is nonnegative and faithful. -/
def FaithfulNonnegDiagonal (C : VE → VP → ℝ) (theta : VP ≃ₗ[ℝ] VE) : Prop :=
  (∀ x, 0 ≤ C (theta x) x) ∧ (∀ x, C (theta x) x = 0 → x = 0)

/-- The ledger form: the symmetric part of the exchanged pairing. -/
noncomputable def ledgerForm (C : VE → VP → ℝ) (theta : VP ≃ₗ[ℝ] VE) (x y : VP) : ℝ :=
  (C (theta x) y + C (theta y) x) / 2

/-- The orientation form: the alternating part of the exchanged pairing. -/
noncomputable def orientationForm (C : VE → VP → ℝ) (theta : VP ≃ₗ[ℝ] VE) (x y : VP) : ℝ :=
  (C (theta x) y - C (theta y) x) / 2

end

variable {Q : Type*}

/-- Formal real combinations of completed preparations, read by every completed test. -/
noncomputable def prepReads (s : Q → Q → ℝ) : (Q →₀ ℝ) →ₗ[ℝ] (Q → ℝ) := Finsupp.linearCombination ℝ fun p e => s e p

/-- Formal real combinations of completed tests, read by every completed preparation. -/
noncomputable def testReads (s : Q → Q → ℝ) : (Q →₀ ℝ) →ₗ[ℝ] (Q → ℝ) := Finsupp.linearCombination ℝ fun e p => s e p

/-- The space of preparations: the combinations over the ones that every test reads as nought. -/
abbrev VP (s : Q → Q → ℝ) := (Q →₀ ℝ) ⧸ LinearMap.ker (prepReads s)

/-- The space of tests: the combinations over the ones that every preparation reads as nought. -/
abbrev VE (s : Q → Q → ℝ) := (Q →₀ ℝ) ⧸ LinearMap.ker (testReads s)

noncomputable def prepClass (s : Q → Q → ℝ) (p : Q) : VP s := Submodule.Quotient.mk (Finsupp.single p 1)

noncomputable def testClass (s : Q → Q → ℝ) (e : Q) : VE s := Submodule.Quotient.mk (Finsupp.single e 1)

/-- **K1, as Paper 5 asks it** (Supplement v7.33, section 44 and the theorem of the ordered score), of a score `s` of
completed tests with completed preparations, the two roles of one completed boundary. On the spaces built from the
score alone there is one bilinear pairing that gives it back, and it is nondegenerate. One linear map of the spaces
carries each completed preparation to the completed test in the opposite role. The diagonal so read is nonnegative and
faithful. So the ledger form is the pairing itself, and no part of it alternates. -/
def K1Holds (s : Q → Q → ℝ) : Prop :=
  ∃ (F : VE s → VP s → ℝ) (θ : VP s ≃ₗ[ℝ] VE s),
    Linearizes s (prepClass s) (testClass s) F ∧ IsBilinear F ∧ IsNondegenerate F ∧
    (∀ F' : VE s → VP s → ℝ, IsBilinear F' → Linearizes s (prepClass s) (testClass s) F' → F' = F) ∧
    (∀ p, θ (prepClass s p) = testClass s p) ∧
    (∀ θ' : VP s ≃ₗ[ℝ] VE s, (∀ p, θ' (prepClass s p) = testClass s p) → θ' = θ) ∧
    FaithfulNonnegDiagonal F θ ∧
    (∀ x y, ledgerForm F θ x y = F (θ x) y) ∧ ∀ x y, orientationForm F θ x y = 0

/-- A bilinear pairing, as a map of maps. -/
noncomputable def asMap {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (F : W → V → ℝ)
    (b : IsBilinear F) : W →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ F b.1 b.2.1 b.2.2.1 b.2.2.2

/-- Two linear maps that agree on every completed preparation are the same. -/
theorem fixed_on_classes {V : Type*} [AddCommGroup V] [Module ℝ V] (N : Submodule ℝ (Q →₀ ℝ))
    (f g : ((Q →₀ ℝ) ⧸ N) →ₗ[ℝ] V)
    (h : ∀ p, f (Submodule.Quotient.mk (Finsupp.single p 1)) = g (Submodule.Quotient.mk (Finsupp.single p 1))) : f = g := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_)
  exact h p

/-- **1. Any score read off by classes that span, through a symmetric, faithful and nonnegative pairing, meets K1.** -/
theorem a_score_read_by_classes_that_span_meets_K1 {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : Q → V)
    (span : Submodule.span ℝ (Set.range φ) = ⊤) (F : V → V → ℝ) (bil : IsBilinear F) (non : IsNondegenerate F)
    (sym : ∀ x y, F x y = F y x) (diag : ∀ x, 0 ≤ F x x ∧ (F x x = 0 → x = 0)) :
    K1Holds fun e p => F (φ e) (φ p) := by
  set s : Q → Q → ℝ := fun e p => F (φ e) (φ p) with hs
  let L := Finsupp.linearCombination ℝ φ
  let B := asMap F bil
  have sur : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]; exact span
  have r1 : ∀ x e, prepReads s x e = F (φ e) (L x) := by
    intro x e
    have : ((LinearMap.proj e).comp (prepReads s) : (Q →₀ ℝ) →ₗ[ℝ] ℝ) = (B (φ e)).comp L := by
      refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
      simp [prepReads, L, B, asMap, hs]
    exact LinearMap.congr_fun this x
  have r2 : ∀ x p, testReads s x p = F (φ p) (L x) := by
    intro x p
    have : ((LinearMap.proj p).comp (testReads s) : (Q →₀ ℝ) →ₗ[ℝ] ℝ) = (B (φ p)).comp L := by
      refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
      simp only [testReads, L, B, asMap, hs, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.proj_apply,
        Finsupp.linearCombination_single, one_smul, LinearMap.mk₂_apply]
      exact sym _ _
    exact LinearMap.congr_fun this x
  have dead : ∀ v, (∀ e, F (φ e) v = 0) → v = 0 := by
    intro v h
    refine non.2 v fun w => ?_
    have hw : w ∈ Submodule.span ℝ (Set.range φ) := by rw [span]; trivial
    have : Submodule.span ℝ (Set.range φ) ≤ LinearMap.ker (B.flip v) := by
      rw [Submodule.span_le]; rintro _ ⟨e, rfl⟩; exact h e
    exact this hw
  have k1 : LinearMap.ker (prepReads s) = LinearMap.ker L := by
    ext x; rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro h; exact dead _ fun e => by rw [← r1, h]; rfl
    · intro h; funext e; rw [r1, h]; simpa using bil.2.2.2 0 (φ e) 0
  have k2 : LinearMap.ker (testReads s) = LinearMap.ker L := by
    ext x; rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro h; exact dead _ fun e => by rw [← r2, h]; rfl
    · intro h; funext e; rw [r2, h]; simpa using bil.2.2.2 0 (φ e) 0
  let q := L.quotKerEquivOfSurjective sur
  let eP : VP s ≃ₗ[ℝ] V := (Submodule.quotEquivOfEq _ _ k1).trans q
  let eE : VE s ≃ₗ[ℝ] V := (Submodule.quotEquivOfEq _ _ k2).trans q
  have cP : ∀ p, eP (prepClass s p) = φ p := by
    intro p
    show q (Submodule.quotEquivOfEq _ _ k1 (Submodule.Quotient.mk _)) = _
    rw [Submodule.quotEquivOfEq_mk]
    show L (Finsupp.single p 1) = _
    simp [L]
  have cE : ∀ e, eE (testClass s e) = φ e := by
    intro e
    show q (Submodule.quotEquivOfEq _ _ k2 (Submodule.Quotient.mk _)) = _
    rw [Submodule.quotEquivOfEq_mk]
    show L (Finsupp.single e 1) = _
    simp [L]
  let P : VE s → VP s → ℝ := fun e p => F (eE e) (eP p)
  have hP : IsBilinear P :=
    ⟨fun e e' p => by simp only [P, map_add, bil.1], fun r e p => by simp only [P, map_smul, bil.2.1],
      fun e p p' => by simp only [P, map_add, bil.2.2.1], fun r e p => by simp only [P, map_smul, bil.2.2.2]⟩
  refine ⟨P, eP.trans eE.symm, fun e p => by simp only [P, cP, cE, hs], hP, ⟨fun e h => ?_, fun p h => ?_⟩,
    fun F' b' l' => ?_, fun p => ?_, fun θ' h' => ?_, ⟨fun x => ?_, fun x h => ?_⟩, fun x y => ?_, fun x y => ?_⟩
  · exact eE.map_eq_zero_iff.1 (non.1 _ fun v => by simpa [P] using h (eP.symm v))
  · exact eP.map_eq_zero_iff.1 (non.2 _ fun v => by simpa [P] using h (eE.symm v))
  · have : asMap F' b' = asMap P hP := by
      refine fixed_on_classes _ _ _ fun e => fixed_on_classes _ _ _ fun p => ?_
      exact (l' e p).trans (show s e p = F (eE (testClass s e)) (eP (prepClass s p)) by rw [cE, cP])
    funext e p
    exact LinearMap.congr_fun (LinearMap.congr_fun this e) p
  · rw [LinearEquiv.trans_apply, cP, ← cE, LinearEquiv.symm_apply_apply]
  · refine LinearEquiv.toLinearMap_injective (fixed_on_classes _ _ _ fun p => ?_)
    refine (h' p).trans ?_
    show _ = (eP.trans eE.symm) (prepClass s p)
    rw [LinearEquiv.trans_apply, cP, ← cE, LinearEquiv.symm_apply_apply]
  · simp only [P, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]; exact (diag _).1
  · simp only [P, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at h
    exact eP.map_eq_zero_iff.1 ((diag _).2 h)
  · simp only [ledgerForm, P, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [sym (eP y) (eP x)]; ring
  · simp only [orientationForm, P, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [sym (eP y) (eP x)]; ring

end Minimal.Asked

namespace Minimal.Stages

open Simple (Bits turn Step step steps val done self size_nonneg size_zero)
open Minimal.Asked

variable [Movers] {k m n : ℕ}

/-! ## 2. Trials on the page -/

/-- lines go from a page when no record stops any of them as it comes -/
def Goes : List (Line n (Movers.many (n + 1))) → Page n → Prop
  | [], _ => True
  | ℓ :: w, P => ¬ Stopped (Movers.mv (n + 1)) P.book ℓ ∧ Goes w (cross (Movers.mv (n + 1)) ℓ P)

/-- the page that lines leave -/
def left (w : List (Line n (Movers.many (n + 1)))) (P : Page n) : Page n := Minimal.run (Movers.mv (n + 1)) w P

theorem left_append (w w' : List (Line n (Movers.many (n + 1)))) (P : Page n) : left (w ++ w') P = left w' (left w P) := Minimal.run_append _ w w' P

theorem goes_append (w w' : List (Line n (Movers.many (n + 1)))) : ∀ P : Page n, Goes (w ++ w') P ↔ Goes w P ∧ Goes w' (left w P) := by
  induction w with
  | nil => exact fun P => by simp [Goes, left]
  | cons ℓ w ih => intro P; rw [List.cons_append]; simp only [Goes]; rw [ih, and_assoc]; rfl

theorem goes_holds (w : Run (n + 1)) : ∀ P : Page n, P.book = ∅ → Goes (w.map .hold) P := by
  induction w with
  | nil => exact fun _ _ => trivial
  | cons s w ih =>
    intro P h
    have ns : ¬ Stopped (Movers.mv (n + 1)) P.book (.hold s) := by rw [h]; exact nothing_is_stopped _ _
    exact ⟨ns, ih _ (by rw [show cross (Movers.mv (n + 1)) (.hold s) P = { P with ring := step (Movers.mv (n + 1)) s P.ring } from if_neg ns]; exact h)⟩

theorem goes_records (l : List (Output n)) : ∀ P : Page n, Goes (l.map .record) P := by
  induction l with
  | nil => exact fun _ => trivial
  | cons o l ih => exact fun P => ⟨fun h => h, ih _⟩

/-- the lines that do a run of the rings that are read -/
noncomputable def linesFor (u : Run n) : Run (n + 1) := (lines_for u).choose
theorem linesFor_do (u : Run n) (P : Page n) (h : P.book = ∅) : (left ((linesFor u).map .hold) P).reads = run u P.reads ∧ (left ((linesFor u).map .hold) P).book = ∅ := by
  rw [left, lines_go _ P h]; exact ⟨(lines_for u).choose_spec P.ring, h⟩

/-- **a trial:** do a run, and try every output for a record -/
noncomputable def trial (u : Run n) : List (Line n (Movers.many (n + 1))) := (linesFor u).map .hold ++ (outputs n).map .record

/-- the outputs that a reading shows marked -/
def marked (x : Reading n) : Finset (Output n) := Finset.univ.filter fun o => side o.2 (x o.1) = true
/-- the outputs that two readings have alike -/
def alikeAt (x y : Reading n) : Finset (Output n) := Finset.univ.filter fun o => side o.2 (x o.1) = side o.2 (y o.1)

omit [Movers] in
theorem alikeAt_card (x y : Reading n) : (alikeAt x y).card = alike x y := by
  rw [alikeAt, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]; simp only [side]
  rcases x a with ⟨p, q⟩; rcases y a with ⟨r, s⟩; cases p <;> cases q <;> cases r <;> cases s <;> rfl

/-- after the test for `e`, as many outputs stand marked as `e` and `x` have alike. Which they are may differ, for a turn hands the one output to the other -/
theorem marked_after_test (e x : Reading n) : (marked (run (test e) x)).card = (alikeAt e x).card := by
  rw [alikeAt_card, marked, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool, test_does]
  have : ∀ p q : Place, ((if side true (turn^[knocks p] q) = true then 1 else 0) + if side false (turn^[knocks p] q) = true then 1 else 0) = (p.1 == q.1).toNat + (p.2 == q.2).toNat := by decide
  exact this (e a) (x a)

/-- **what a trial does.** From any page with a blank book it goes, no line stopped. It leaves the outputs marked after the run in the book, and nothing else, and the rings as the run leaves them -/
theorem trial_does (u : Run n) (P : Page n) (h : P.book = ∅) : Goes (trial u) P ∧ (left (trial u) P).book = marked (run u P.reads) ∧ (left (trial u) P).reads = run u P.reads := by
  obtain ⟨h1, h2⟩ := linesFor_do u P h
  refine ⟨(goes_append _ _ _).2 ⟨goes_holds _ P h, goes_records _ _⟩, ?_, ?_⟩
  · rw [trial, left_append, left, (record_all (Movers.mv (n + 1)) (outputs n) _).2, h2, Finset.empty_union]
    have all : (outputs n).toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun o => List.mem_toFinset.2 (mem_outputs o)
    rw [all, marked]; simp only [Page.shows, h1]
  · rw [trial, left_append, left, (record_all (Movers.mv (n + 1)) (outputs n) _).1, h1]

/-- whatever lines are crossed after, the bill is never more than the outputs there are -/
theorem there_is_room (w : List (Line n (Movers.many (n + 1)))) (P : Page n) : (left w P).book.card ≤ 2 * n :=
  (Finset.card_le_univ _).trans (by simp [Fintype.card_prod, mul_comm])

/-- what a page reads, and what its book holds, settle what lines leave of both, and whether they go. Nothing else about the rings counts -/
theorem goes_by_what_is_read (w : List (Line n (Movers.many (n + 1)))) : ∀ P Q : Page n, P.reads = Q.reads → P.book = Q.book →
    (left w P).reads = (left w Q).reads ∧ (left w P).book = (left w Q).book ∧ (Goes w P ↔ Goes w Q) := by
  induction w with
  | nil => exact fun P Q h1 h2 => ⟨h1, h2, Iff.rfl⟩
  | cons ℓ w ih =>
    intro P Q h1 h2
    have st : Stopped (Movers.mv (n + 1)) P.book ℓ ↔ Stopped (Movers.mv (n + 1)) Q.book ℓ := by rw [h2]
    have one : (cross (Movers.mv (n + 1)) ℓ P).reads = (cross (Movers.mv (n + 1)) ℓ Q).reads ∧ (cross (Movers.mv (n + 1)) ℓ P).book = (cross (Movers.mv (n + 1)) ℓ Q).book := by
      by_cases s : Stopped (Movers.mv (n + 1)) P.book ℓ
      · rw [show cross (Movers.mv (n + 1)) ℓ P = held ℓ P from if_pos s, show cross (Movers.mv (n + 1)) ℓ Q = held ℓ Q from if_pos (st.1 s)]
        exact ⟨held_by_what_is_read ℓ P Q h1 h2, by rw [held_book, held_book]; exact h2⟩
      · have s' := fun q => s (st.2 q)
        rcases ℓ with (r | j) | o
        · rw [show cross (Movers.mv (n + 1)) (.hold (.inl r)) P = { P with ring := step (Movers.mv (n + 1)) (.inl r) P.ring } from if_neg s,
            show cross (Movers.mv (n + 1)) (.hold (.inl r)) Q = { Q with ring := step (Movers.mv (n + 1)) (.inl r) Q.ring } from if_neg s']
          refine ⟨funext fun a => ?_, h2⟩
          have ha : told (P.ring 0) (P.ring a.succ) = told (Q.ring 0) (Q.ring a.succ) := congrFun h1 a
          show told (if (0 : Fin (n + 1)) = r then turn (P.ring 0) else P.ring 0) (if a.succ = r then turn (P.ring a.succ) else P.ring a.succ) =
            told (if (0 : Fin (n + 1)) = r then turn (Q.ring 0) else Q.ring 0) (if a.succ = r then turn (Q.ring a.succ) else Q.ring a.succ)
          have key : ∀ (p q : Bool) (x y z w : Place), told x y = told z w → told (if p then turn x else x) (if q then turn y else y) = told (if p then turn z else z) (if q then turn w else w) := by decide
          have := key (decide ((0 : Fin (n + 1)) = r)) (decide (a.succ = r)) _ _ _ _ ha
          simpa using this
        · rw [read_against_another _ j P s, read_against_another _ j Q s']
          have all : P.all = Q.all := by rw [Page.all, Page.all, h1]
          refine ⟨by rw [all], ?_⟩
          rw [show cross (Movers.mv (n + 1)) (.hold (.inr j)) P = { P with ring := step (Movers.mv (n + 1)) (.inr j) P.ring } from if_neg s,
            show cross (Movers.mv (n + 1)) (.hold (.inr j)) Q = { Q with ring := step (Movers.mv (n + 1)) (.inr j) Q.ring } from if_neg s']; exact h2
        · have e : ∀ R : Page n, cross (Movers.mv (n + 1)) (.record o) R = if R.shows o then { R with book := insert o R.book } else R := fun R => if_neg fun h => h
          have sh : P.shows o = Q.shows o := by rw [Page.shows, Page.shows, h1]
          rw [e, e, sh]; split_ifs
          · exact ⟨h1, by rw [h2]⟩
          · exact ⟨h1, h2⟩
    obtain ⟨a, b, c⟩ := ih _ _ one.1 one.2
    exact ⟨a, b, and_congr (not_congr st) c⟩

/-! ## 3. The chain's K1 -/

/-- the comparison of two readings: one for each output they have alike, less half of the full bill -/
def pairScore (e x : Reading n) : ℝ := (alikeAt e x).card - n

omit [Movers] in
theorem pairScore_is (e x : Reading n) : pairScore e x = (star (vec e) ⬝ᵥ vec x).re / 2 := by
  rw [pairScore, alikeAt_card]; have := Simple.score_is e x; rw [← alike_is] at this; push_cast at this; exact this

theorem families_run (E P : Fam n) : (scores E nothing P : ℝ) = (star (num E) ⬝ᵥ num P).re / 2 := by rw [scores_eq, mat_nothing, one_mulVec]

/-- a comparison read by numbers that span is as Paper 5 asks -/
theorem as_asked {Q : Type*} (φ : Q → Fin n → ℂ) (span : Submodule.span ℝ (Set.range φ) = ⊤) : K1Holds fun e p : Q => (star (φ e) ⬝ᵥ φ p).re / 2 := by
  refine a_score_read_by_classes_that_span_meets_K1 φ span (fun x y => (star x ⬝ᵥ y).re / 2) ?_ ?_ ?_ ?_
  · refine ⟨fun e e' p => ?_, fun r e p => ?_, fun e p p' => ?_, fun r e p => ?_⟩
    · simp only [star_add, add_dotProduct, add_re]; ring
    · show (star (r • e) ⬝ᵥ p).re / 2 = r * ((star e ⬝ᵥ p).re / 2)
      rw [star_smul, smul_dotProduct, star_trivial, real_smul, re_ofReal_mul]; ring
    · simp only [dotProduct_add, add_re]; ring
    · show (star e ⬝ᵥ (r • p)).re / 2 = r * ((star e ⬝ᵥ p).re / 2)
      rw [dotProduct_smul, real_smul, re_ofReal_mul]; ring
  · refine ⟨fun e h => (size_zero e).mp ?_, fun p h => (size_zero p).mp ?_⟩
    · have := h e; linarith
    · have := h p; linarith
  · intro x y
    show (star x ⬝ᵥ y).re / 2 = (star y ⬝ᵥ x).re / 2
    rw [← conj_re (star y ⬝ᵥ x)]; congr 2; simp [dotProduct, map_sum, mul_comm]
  · refine fun x => ⟨?_, fun h => (size_zero x).mp (by linarith)⟩
    show 0 ≤ (star x ⬝ᵥ x).re / 2
    rw [size_nonneg]; exact div_nonneg (Finset.sum_nonneg fun _ _ => normSq_nonneg _) zero_le_two

/-- single readings span every number -/
theorem span_readings (n : ℕ) : Submodule.span ℝ (Set.range (vec (n := n))) = ⊤ := by
  rw [eq_top_iff, ← span_numbers n, Submodule.span_le]
  rintro _ ⟨P, rfl⟩
  induction P with
  | nil => simp [num]
  | cons x P ih => rw [show num (x :: P) = vec x + num P by simp [num]]; exact Submodule.add_mem _ (Submodule.subset_span ⟨x, rfl⟩) ih

omit [Movers] in
/-- two classes are one exactly when no test tells them apart, and that is when their numbers are one -/
theorem classes_told {Q : Type*} (φ : Q → Fin n → ℂ) (s : Q → Q → ℝ) (hs : ∀ e p, s e p = (star (φ e) ⬝ᵥ φ p).re / 2) (span : Submodule.span ℝ (Set.range φ) = ⊤) (x y : Q) :
    (prepClass s x = prepClass s y ↔ φ x = φ y) ∧ (testClass s x = testClass s y ↔ φ x = φ y) := by
  have sym : ∀ v w : Fin n → ℂ, (star v ⬝ᵥ w).re = (star w ⬝ᵥ v).re := fun v w => by rw [← conj_re (star w ⬝ᵥ v)]; congr 1; simp [dotProduct, map_sum, mul_comm]
  have dead : ∀ v w : Fin n → ℂ, (∀ e, (star (φ e) ⬝ᵥ v).re = (star (φ e) ⬝ᵥ w).re) → v = w := fun v w h => by
    let f : (Fin n → ℂ) →ₗ[ℝ] ℝ :=
      { toFun := fun e => (star e ⬝ᵥ (v - w)).re
        map_add' := fun a b => by simp only [star_add, add_dotProduct, add_re]
        map_smul' := fun c a => by simp only [star_smul, star_trivial, smul_dotProduct, real_smul, re_ofReal_mul, RingHom.id_apply, smul_eq_mul] }
    have f0 : f = 0 := LinearMap.ext_on span (by rintro _ ⟨e, rfl⟩; show (star (φ e) ⬝ᵥ (v - w)).re = 0; rw [dotProduct_sub, sub_re, h, sub_self])
    exact sub_eq_zero.mp ((size_zero _).mp (LinearMap.congr_fun f0 (v - w)))
  constructor
  · rw [prepClass, prepClass, Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp only [prepReads, Finsupp.linearCombination_single, one_smul]
    exact ⟨fun h => dead _ _ fun e => by have := congrFun h e; simp only [hs] at this; linarith, fun h => funext fun e => by simp only [hs, h]⟩
  · rw [testClass, testClass, Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp only [testReads, Finsupp.linearCombination_single, one_smul]
    exact ⟨fun h => dead _ _ fun e => by have := congrFun h e; simp only [hs] at this; rw [sym (φ e), sym (φ e)]; linarith, fun h => funext fun e => by simp only [hs, h]⟩

/-- **the chain's K1,** clause by clause -/
structure Clauses1 (n : ℕ) : Prop where
  /-- the comparison is linear in each, faithful and never less than nought on itself, with the two roles exchanged by one map, as Paper 5 asks -/
  as_Paper_5_asks : K1Holds (pairScore (n := n))
  /-- two readings are one completed preparation, and one completed test, exactly when they are the same -/
  told_by_the_data : ∀ x y : Reading n, (prepClass pairScore x = prepClass pairScore y ↔ x = y) ∧ (testClass pairScore x = testClass pairScore y ↔ x = y)
  /-- and a page can read anything -/
  every_reading : ∀ x : Reading n, ∃ P : Page n, P.book = ∅ ∧ P.reads = x
  /-- the comparison is run: cross the test for `e` from `x`, and as many outputs stand marked as `e` and `x` have alike -/
  is_run : ∀ e x : Reading n, (marked (run (test e) x)).card = (alikeAt e x).card ∧ (scores [e] nothing [x] : ℝ) = pairScore e x
  /-- a full bill is drawn, no bill is more, and there is room for it -/
  bills : (∃ x : Reading n, (marked x).card = 2 * n) ∧ ∀ x : Reading n, (marked x).card ≤ 2 * n
  /-- and it is a trial on the page: do the test's run, and try every output. It goes, it draws as many outputs as `e` and `x` have alike, and the comparison is its bill less half of the full bill.
  Whatever lines follow, there is room for the bill of it all -/
  is_a_trial : ∀ (e : Reading n) (P : Page n), P.book = ∅ → Goes (trial (test e)) P ∧ (left (trial (test e)) P).book = marked (run (test e) P.reads) ∧ (left (trial (test e)) P).book.card = (alikeAt e P.reads).card ∧
    pairScore e P.reads = (left (trial (test e)) P).book.card - n ∧ ∀ w, (left (trial (test e) ++ w) P).book.card ≤ 2 * n
  /-- the whole drawing: from some page every output is drawn in one trial, for the full bill, and nothing after it adds to the bill -/
  whole : ∃ P : Page n, P.book = ∅ ∧ Goes (trial []) P ∧ (left (trial []) P).book = Finset.univ ∧ (left (trial []) P).book.card = 2 * n ∧ ∀ w, (left (trial [] ++ w) P).book.card = 2 * n
  /-- the comparison of families that adds up their members' is half the net counts, output by output -/
  families : ∀ E P : Fam n, (E.map fun e => (P.map (pairScore e)).sum).sum = ∑ o, 1 / 2 * ((count E o : ℝ) * (count P o : ℝ))
  /-- it is what is paid with nothing crossed between -/
  families_are_run : ∀ E P : Fam n, (scores E nothing P : ℝ) = (E.map fun e => (P.map (pairScore e)).sum).sum
  /-- it too is as Paper 5 asks, and its classes are the net counts -/
  families_as_Paper_5_asks : K1Holds fun E P : Fam n => (scores E nothing P : ℝ)
  families_told : ∀ P P' : Fam n, (prepClass (fun E P : Fam n => (scores E nothing P : ℝ)) P = prepClass (fun E P : Fam n => (scores E nothing P : ℝ)) P' ↔ ∀ o, count P o = count P' o) ∧
    (testClass (fun E P : Fam n => (scores E nothing P : ℝ)) P = testClass (fun E P : Fam n => (scores E nothing P : ℝ)) P' ↔ ∀ o, count P o = count P' o)

theorem clauses1 (n : ℕ) : Clauses1 n := by
  have ps : (pairScore (n := n)) = fun e p => (star (vec e) ⬝ᵥ vec p).re / 2 := funext fun e => funext fun p => pairScore_is e p
  have fs : (fun E P : Fam n => (scores E nothing P : ℝ)) = fun E P => (star (num E) ⬝ᵥ num P).re / 2 := funext fun E => funext fun P => families_run E P
  have fr : ∀ E P : Fam n, (scores E nothing P : ℝ) = (E.map fun e => (P.map (pairScore e)).sum).sum := fun E P => by
    have one : ∀ e x : Reading n, pairScore e x = ((score e [] x : ℤ) : ℝ) := fun e x => by rw [pairScore, alikeAt_card, score]; push_cast; rfl
    simp only [scores, nothing, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one]
    rw [show ((E.map fun e => (P.map fun x => score e [] x).sum).sum : ℝ) = (((E.map fun e => (P.map fun x => score e [] x).sum).sum : ℤ) : ℝ) from rfl, Int.cast_list_sum, List.map_map]
    congr 1; refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp]; rw [Int.cast_list_sum, List.map_map]; congr 1; exact List.map_congr_left fun x _ => (one e x).symm
  have fullb : (marked (fun _ => (true, true) : Reading n)) = Finset.univ := Finset.filter_true_of_mem fun o _ => by cases o.2 <;> rfl
  have cardu : (Finset.univ : Finset (Output n)).card = 2 * n := by simp [Fintype.card_prod, mul_comm]
  refine
    { as_Paper_5_asks := by rw [ps]; exact as_asked vec (span_readings n)
      told_by_the_data := fun x y => ?_
      every_reading := fun x => ⟨blank x, rfl, blank_reads x⟩
      is_run := fun e x => ⟨by rw [marked_after_test], by rw [families_run, show num [e] = vec e by simp [num], show num [x] = vec x by simp [num], pairScore_is]⟩
      bills := ⟨⟨fun _ => (true, true), by rw [fullb, cardu]⟩, fun x => (Finset.card_le_univ _).trans cardu.le⟩
      is_a_trial := fun e P h => ?_
      whole := ?_
      families := fun E P => ?_
      families_are_run := fr
      families_as_Paper_5_asks := by rw [fs]; exact as_asked num (span_numbers n)
      families_told := fun P P' => ?_ }
  · have := classes_told vec pairScore pairScore_is (span_readings n) x y
    exact ⟨this.1.trans vec_injective.eq_iff, this.2.trans vec_injective.eq_iff⟩
  · obtain ⟨a, b, -⟩ := trial_does (test e) P h
    have b' : (left (trial (test e)) P).book.card = (alikeAt e P.reads).card := by rw [b, marked_after_test]
    exact ⟨a, b, b', by rw [b', pairScore], fun w => there_is_room _ P⟩
  · obtain ⟨a, b, c⟩ := trial_does [] (blank (fun _ => (true, true)) : Page n) rfl
    have b' : (left (trial []) (blank (fun _ => (true, true)) : Page n)).book = Finset.univ := by rw [b, blank_reads]; exact fullb
    refine ⟨_, rfl, a, b', by rw [b', cardu], fun w => ?_⟩
    rw [left_append]
    refine le_antisymm (there_is_room _ _) ?_
    rw [← cardu, ← b']; exact Finset.card_le_card (the_book_only_grows _ w _)
  · rw [← fr, families_run, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [dotProduct, re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.star_apply, number_and_counts, number_and_counts]
    simp [mul_re]; ring
  · have := classes_told num (fun E P : Fam n => (scores E nothing P : ℝ)) families_run (span_numbers n) P P'
    exact ⟨this.1.trans (told_by_counts P P'), this.2.trans (told_by_counts P P')⟩

end Minimal.Stages
#print axioms Minimal.Stages.goes_by_what_is_read
#print axioms Minimal.Stages.clauses1

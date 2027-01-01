/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import ExactShares
import AFiniteOccupant

/-!
# How often the system is found at a strip

This file proves Born's rule for the position of a system, for an occupant with two properties (`Good`): only what is
drawn is written on the page, and the relative frequency of an answer does not depend on what is asked later. Both
properties are proved of the occupant of the foundation in `Everything.lean` and `ThePageAsWritten.lean`.

* `elsewhere_none`: what happens among the other strips does not change how often the system is found at this one.
* `born_for_a_finite_occupant`: for each run there is a finite list of courses with the following property. Every such
  occupant that performs the courses of the list again and again finds the system at a strip with exactly the Born
  share.

The relative frequencies satisfy a system of linear equations (`equations`), and by `ExactShares.lean` the Born shares
are its only solution. Each equation uses finitely many courses. The list of the theorem consists of the courses used in
the equations that determine one number.
-/

set_option autoImplicit false

open Matrix Complex Filter Topology

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several One ids asks asks_perm question_and_several several_run ids_several)

variable {n : ℕ}

/-! ## The two properties -/

namespace Occupant
variable (O : Occupant)

end Occupant

/-- The two properties. -/
structure Good (O : Occupant) : Prop where
  /-- Only what is drawn is written on the page. -/
  drawn : ∀ {n : ℕ} (p : Course n) x, Proper p → Left p → O.Does p x → ∃ w ∈ draw (act p), w.yes = O.page x
  /-- The relative frequency of an answer does not depend on what is done and asked later. -/
  later : ∀ {n m m' : ℕ} (b : Course n) (q : Course m) (q' : Course m'), Later b q → Later b q' → Proper q → Proper q' →
    Left b → O.Again q → O.Again q' → ∀ i ∈ ids (act b), ∀ r, O.Comes q i r → O.Comes q' i r

/-! ## The relative frequency as a number -/

section
variable {O : Occupant}

theorem comes_some (p : Course n) (i : ℕ) (a : O.Again p) : ∃ r, O.Comes p i r := by
  classical
  have := O.finite
  obtain ⟨y, k, -, -, h⟩ := it_has_a_how_often O.step O.start (fun x => decide (O.Does p x)) (fun x => decide (O.Does p x ∧ i ∈ O.page x))
    (fun x hx => by simp only [decide_eq_true_eq] at hx ⊢; exact hx.1) (fun T => by simpa using a T)
  exact ⟨_, h⟩

open Classical in

/-- The relative frequency of yes to question `i`, as a number. -/
noncomputable def rate (O : Occupant) (p : Course n) (i : ℕ) : ℝ := if h : ∃ r, O.Comes p i r then h.choose else 0

theorem comes_rate (p : Course n) (i : ℕ) (a : O.Again p) : O.Comes p i (rate O p i) := by
  have h := comes_some p i a
  rw [rate, dif_pos h]; exact h.choose_spec

theorem rate_is {p : Course n} {i : ℕ} {r : ℝ} (h : O.Comes p i r) : rate O p i = r := by
  have e : ∃ r, O.Comes p i r := ⟨r, h⟩
  rw [rate, dif_pos e]; exact tendsto_nhds_unique e.choose_spec h

theorem SameDrawing.symm {p q : Act n} (h : SameDrawing p q) : SameDrawing q p := ⟨h.1.symm, h.2.symm⟩
theorem SameDrawing.trans {p q r : Act n} (h : SameDrawing p q) (k : SameDrawing q r) : SameDrawing p r := ⟨h.1.trans k.1, h.2.trans k.2⟩

theorem does_same {p q : Course n} (h : SameDrawing (act p) (act q)) : O.Does p = O.Does q := funext fun _ => propext
  ⟨fun ⟨u, e, k⟩ => ⟨u, e, k.trans h⟩, fun ⟨u, e, k⟩ => ⟨u, e, k.trans h.symm⟩⟩
theorem again_same {p q : Course n} (h : SameDrawing (act p) (act q)) : O.Again p ↔ O.Again q := by
  unfold Occupant.Again; rw [does_same h]
theorem comes_same {p q : Course n} (h : SameDrawing (act p) (act q)) : O.Comes p = O.Comes q := by
  unfold Occupant.Comes; rw [does_same h]
theorem rate_same {p q : Course n} (h : SameDrawing (act p) (act q)) (i : ℕ) : rate O p i = rate O q i := by
  unfold rate; rw [comes_same h]

theorem rate_later (G : Good O) {m m' : ℕ} {b : Course n} {q : Course m} {q' : Course m'} (h : Later b q) (h' : Later b q')
    (p : Proper q) (p' : Proper q') (l : Left b) (a : O.Again q) (a' : O.Again q') {i : ℕ} (hi : i ∈ ids (act b)) :
    rate O q i = rate O q' i :=
  (rate_is (G.later b q q' h h' p p' l a a' i hi _ (comes_rate q i a))).symm
end

/-! ## A question at each strip, on rows -/

/-- The way with yes written to the question at its strip. -/
def askAll (ν : Fin n → ℕ) (w : Way n) : Way n := { w with yes := insert (ν w.strip) w.yes }

theorem draw_asks (ν : Fin n → ℕ) (l : List (Fin n)) : ∀ p : Act n,
    draw (asks ν p l) = (draw p).map fun w => if w.strip ∈ l then askAll ν w else w := by
  induction l with
  | nil => intro p; simp [asks]
  | cons a l ih =>
    intro p
    show draw (asks ν (p.ask (ν a) a) l) = _
    rw [ih, draw, List.map_map]
    refine List.map_congr_left fun w _ => ?_
    by_cases x : w.strip = a
    · by_cases y : a ∈ l <;> simp [askWay, askAll, x, y]
    · by_cases y : w.strip ∈ l <;> simp [askWay, askAll, x, y]

theorem ids_asks (ν : Fin n → ℕ) (l : List (Fin n)) : ∀ p : Act n, ids (asks ν p l) = ids p ∪ (l.map ν).toFinset := by
  induction l with
  | nil => intro p; simp [asks]
  | cons a l ih =>
    intro p
    show ids (asks ν (p.ask (ν a) a) l) = _
    rw [ih]; ext k; simp [ids]

/-- The run with a question at every strip. -/
def whole (ν : Fin n → ℕ) (M : Moments n) : Course n := askEach ν (.run M) (List.finRange n)

theorem later_each {m : ℕ} {b : Course n} (ν : Fin m → ℕ) (l : List (Fin m)) : ∀ {q : Course m}, Later b q → Later b (askEach ν q l) := by
  induction l with
  | nil => exact fun h => h
  | cons a l ih => exact fun h => ih (h.ask (ν a) a)

theorem run_new (M : Moments n) (k : ℕ) : k ∉ ids (act (.run M)) := by simp [act, ids]
theorem run_left {M : Moments n} (h : M.amplitude ≠ 0) : Left (.run M) := by
  show total (Act.run M) ≠ 0; rw [total_run]; exact (sum_pos h).ne'
theorem left_each {ν : Fin n → ℕ} (hν : Function.Injective ν) (l : List (Fin n)) (nd : l.Nodup) (p : Course n) (fr : ∀ c ∈ l, ν c ∉ ids (act p))
    (h : Left p) : Left (askEach ν p l) := by
  show total (act _) ≠ 0; rw [act_each, live_asks ν hν l _ nd fr]; exact h
theorem whole_proper {ν : Fin n → ℕ} (hν : Function.Injective ν) (M : Moments n) : Proper (whole ν M) :=
  proper_each hν _ _ (List.nodup_finRange n) (fun _ _ => run_new M _) trivial
theorem whole_left {ν : Fin n → ℕ} (hν : Function.Injective ν) {M : Moments n} (h : M.amplitude ≠ 0) : Left (whole ν M) :=
  left_each hν _ (List.nodup_finRange n) _ (fun _ _ => run_new M _) (run_left h)
theorem whole_ids (ν : Fin n → ℕ) (M : Moments n) (c : Fin n) : ν c ∈ ids (act (whole ν M)) := by
  rw [whole, act_each, ids_asks]; simp

/-- To ask at one strip first and then at the others is the same drawing as to ask at every strip in order. -/
theorem first_then_rest {ν : Fin n → ℕ} (hν : Function.Injective ν) (M : Moments n) (c : Fin n) :
    SameDrawing (act (whole ν M)) (act (askEach ν ((Course.run M).ask (ν c) c) ((List.finRange n).erase c))) := by
  have := every_rule_is_calculated (asks_perm hν (List.perm_cons_erase (List.mem_finRange c)) (List.nodup_finRange n) (.run M))
  rw [whole, act_each, act_each]; exact this

/-- Equal drawings remain equal when the same questions are put afterwards. -/
theorem each_same (ν : Fin n → ℕ) (l : List (Fin n)) {p q : Course n} (h : SameDrawing (act p) (act q)) :
    SameDrawing (act (askEach ν p l)) (act (askEach ν q l)) := by
  rw [act_each, act_each]
  refine ⟨by rw [ids_asks, ids_asks, h.1], ?_⟩
  rw [draw_asks, draw_asks]
  refine h.2.map _ fun w => ?_
  show (if w.strip ∈ l then askAll ν w.next else w.next) = _
  split_ifs <;> rfl

theorem rest_nodup (c : Fin n) : ((List.finRange n).erase c).Nodup := (List.nodup_finRange n).erase c

/-! ## The equations -/

/-- A finite list of courses. Each is proper and has a nonzero total. -/
def Fair (L : List (Σ n, Course n)) : Prop := ∀ p ∈ L, Proper p.2 ∧ Left p.2

/-- The relative frequency at each strip of a run that is asked at every strip. -/
noncomputable def numbers (O : Occupant) (j : Σ n, Moments n × Fin n) : ℝ := rate O (whole Fin.val j.2.1) j.2.2.val

/-- **The linear equations that hold for every good occupant, each for a finite list of courses.** -/
noncomputable def equations : Submodule ℝ (((Σ n, Moments n × Fin n) →₀ ℝ) × ℝ) where
  carrier := {e | ∃ L, Fair L ∧ ∀ O : Occupant, Good O → (∀ p ∈ L, O.Again p.2) → Finsupp.linearCombination ℝ (numbers O) e.1 = e.2}
  zero_mem' := ⟨[], by simp [Fair], fun O _ _ => by simp⟩
  add_mem' := by
    rintro a b ⟨L, f, h⟩ ⟨K, g, k⟩
    refine ⟨L ++ K, fun p hp => (List.mem_append.1 hp).elim (f p) (g p), fun O G A => ?_⟩
    rw [Prod.fst_add, Prod.snd_add, map_add, h O G fun p hp => A p (List.mem_append_left _ hp), k O G fun p hp => A p (List.mem_append_right _ hp)]
  smul_mem' := by
    rintro r a ⟨L, f, h⟩
    exact ⟨L, f, fun O G A => by rw [Prod.smul_fst, Prod.smul_snd, map_smul, h O G A]⟩

theorem at_whole {O : Occupant} (G : Good O) {ν : Fin n → ℕ} (hν : Function.Injective ν) {M : Moments n} (h : M.amplitude ≠ 0) {x : O.X}
    (d : O.Does (whole ν M) x) : ∃ s : Fin n, O.page x = {ν s} := by
  obtain ⟨w, hw, e⟩ := G.drawn _ x (whole_proper hν M) (whole_left hν h) d
  rw [whole, act_each, draw_asks] at hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
  have : v.yes = ∅ := Finset.subset_empty.1 (yes_in (Act.run M) v hv)
  exact ⟨v.strip, by rw [← e]; simp [askAll, this]⟩

/-- The system is found at exactly one strip, and hence the relative frequencies of a run add up to one. -/
theorem they_make_one (M : Moments n) (h : M.amplitude ≠ 0) :
    ((∑ c, Finsupp.single (⟨n, M, c⟩ : Σ n, Moments n × Fin n) (1 : ℝ), 1) : _ × ℝ) ∈ equations := by
  classical
  refine ⟨[⟨n, whole Fin.val M⟩], fun p hp => by
    obtain rfl := List.mem_singleton.1 hp; exact ⟨whole_proper Fin.val_injective M, whole_left Fin.val_injective h⟩, fun O G A => ?_⟩
  have a : O.Again (whole Fin.val M) := A _ List.mem_cons_self
  have t := tendsto_finsetSum Finset.univ fun (c : Fin n) _ => comes_rate (whole Fin.val M) c.val a
  have one : ∀ᶠ T : ℕ in atTop, (1 : ℝ) = ∑ c : Fin n,
      (moments O.step O.start (fun x => decide (O.Does (whole Fin.val M) x ∧ c.val ∈ O.page x)) T : ℝ) /
        moments O.step O.start (fun x => decide (O.Does (whole Fin.val M) x)) T := by
    obtain ⟨s, -, hs⟩ := a 0
    filter_upwards [eventually_gt_atTop s] with T hT
    have pos : (moments O.step O.start (fun x => decide (O.Does (whole Fin.val M) x)) T : ℝ) ≠ 0 := by
      have : 0 < moments O.step O.start (fun x => decide (O.Does (whole Fin.val M) x)) T := by
        rw [moments, Finset.card_pos]; exact ⟨s, by simp [hT, hs]⟩
      exact_mod_cast this.ne'
    rw [← Finset.sum_div, eq_div_iff pos, one_mul, ← Nat.cast_sum]
    congr 1
    unfold moments
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨hu, d⟩
        obtain ⟨s, e⟩ := at_whole G Fin.val_injective h d
        exact ⟨s, hu, d, by rw [e]; simp⟩
      · rintro ⟨c, hu, d, -⟩; exact ⟨hu, d⟩
    · intro c _ d _ cd
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu hv
      simp only [Finset.mem_filter, decide_eq_true_eq] at hu hv
      obtain ⟨s, e⟩ := at_whole G Fin.val_injective h hu.2.1
      rw [e, Finset.mem_singleton] at hu hv
      exact cd (Fin.ext (hu.2.2.trans hv.2.2.symm))
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' one) t
  simp only [map_sum, Finsupp.linearCombination_single, one_smul]
  exact this.symm

/-- The name of a question is immaterial. -/
theorem names_apart {ν μ : Fin n → ℕ} (hν : Function.Injective ν) (hμ : Function.Injective μ) (ap : ∀ a b, ν a ≠ μ b) (M : Moments n)
    (h : M.amplitude ≠ 0) (c : Fin n) : ∃ L, Fair L ∧ ∀ O : Occupant, Good O → (∀ p ∈ L, O.Again p.2) →
      rate O (whole ν M) (ν c) = rate O (whole μ M) (μ c) := by
  classical
  let l := List.finRange n
  have nd := List.nodup_finRange n
  have f1 : ∀ d ∈ l, μ d ∉ ids (act (whole ν M)) := fun d _ q => by
    rw [whole, act_each, ids_asks] at q
    simp only [act, ids, Finset.empty_union, List.mem_toFinset, List.mem_map] at q
    obtain ⟨a, -, e⟩ := q; exact ap a d e
  have f2 : ∀ d ∈ l, ν d ∉ ids (act (whole μ M)) := fun d _ q => by
    rw [whole, act_each, ids_asks] at q
    simp only [act, ids, Finset.empty_union, List.mem_toFinset, List.mem_map] at q
    obtain ⟨a, -, e⟩ := q; exact ap d a e.symm
  let C := askEach μ (whole ν M) l
  let D := askEach ν (whole μ M) l
  have pC : Proper C := proper_each hμ l _ nd f1 (whole_proper hν M)
  have pD : Proper D := proper_each hν l _ nd f2 (whole_proper hμ M)
  have lC : Left C := left_each hμ l nd _ f1 (whole_left hν h)
  have rows : ∀ ν μ : Fin n → ℕ, draw (act (askEach μ (whole ν M) l)) = (row M).map fun w => askAll μ (askAll ν w) := fun ν μ => by
    rw [act_each, draw_asks, whole, act_each, draw_asks, List.map_map]
    refine List.map_congr_left fun w _ => ?_
    simp [l]
  have CD : SameDrawing (act C) (act D) := by
    refine ⟨?_, ?_⟩
    · simp only [C, D]; rw [act_each, act_each, ids_asks, ids_asks, whole, whole, act_each, act_each, ids_asks, ids_asks]
      ext k; simp only [Finset.mem_union]; tauto
    · simp only [C, D]; rw [rows, rows]
      have : (row M).map (fun w => askAll μ (askAll ν w)) = (row M).map fun w => askAll ν (askAll μ w) :=
        List.map_congr_left fun w _ => by simp [askAll, Finset.insert_comm]
      rw [this]; exact .refl _
  refine ⟨[⟨n, whole ν M⟩, ⟨n, whole μ M⟩, ⟨n, C⟩], ?_, fun O G A => ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨whole_proper hν M, whole_left hν h⟩
    · exact ⟨whole_proper hμ M, whole_left hμ h⟩
    · exact ⟨pC, lC⟩
  have a1 := A _ (List.mem_cons_self)
  have a2 := A ⟨n, whole μ M⟩ (by simp)
  have a3 := A ⟨n, C⟩ (by simp)
  have s1 := rate_later G (.now) (later_each μ l .now) (whole_proper hν M) pC (whole_left hν h) a1 a3 (whole_ids ν M c)
  have s2 := rate_later G (.now) (later_each ν l .now) (whole_proper hμ M) pD (whole_left hμ h) a2 ((again_same CD).1 a3) (whole_ids μ M c)
  have both : ∀ x, O.Does C x → (ν c ∈ O.page x ↔ μ c ∈ O.page x) := fun x d => by
    obtain ⟨w, hw, e⟩ := G.drawn C x pC lC d
    rw [show draw (act C) = _ from rows ν μ] at hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    have : v.yes = ∅ := Finset.subset_empty.1 (yes_in (Act.run M) v hv)
    rw [← e]
    simp [askAll, this, ap, Ne.symm (ap _ _), hν.eq_iff, hμ.eq_iff]
  have s3 : rate O C (ν c) = rate O C (μ c) := by
    have : O.Comes C (ν c) = O.Comes C (μ c) := by
      unfold Occupant.Comes
      have : (fun x => decide (O.Does C x ∧ ν c ∈ O.page x)) = fun x => decide (O.Does C x ∧ μ c ∈ O.page x) :=
        funext fun x => decide_eq_decide.2 (and_congr_right (both x))
      rw [this]
    unfold rate; rw [this]
  exact s1.trans (s3.trans ((rate_same CD _).trans s2.symm))

theorem names {ν μ : Fin n → ℕ} (hν : Function.Injective ν) (hμ : Function.Injective μ) (M : Moments n)
    (h : M.amplitude ≠ 0) (c : Fin n) : ∃ L, Fair L ∧ ∀ O : Occupant, Good O → (∀ p ∈ L, O.Again p.2) →
      rate O (whole ν M) (ν c) = rate O (whole μ M) (μ c) := by
  let K := (∑ a, ν a) + (∑ a, μ a) + 1
  let κ : Fin n → ℕ := fun a => K + a.val
  have hκ : Function.Injective κ := fun a b e => Fin.ext (Nat.add_left_cancel e)
  have b1 : ∀ a, ν a ≤ ∑ a, ν a := fun a => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have b2 : ∀ a, μ a ≤ ∑ a, μ a := fun a => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  obtain ⟨L, f, l⟩ := names_apart hν hκ (fun a b => by have := b1 a; simp only [κ, K]; omega) M h c
  obtain ⟨L', f', l'⟩ := names_apart hμ hκ (fun a b => by have := b2 a; simp only [κ, K]; omega) M h c
  exact ⟨L ++ L', fun p hp => (List.mem_append.1 hp).elim (f p) (f' p), fun O G A =>
    (l O G fun p hp => A p (List.mem_append_left _ hp)).trans (l' O G fun p hp => A p (List.mem_append_right _ hp)).symm⟩

/-- What happens among the other strips does not change how often the system is found at this one. This uses the
calculus and the second property. -/
theorem elsewhere_none (k : Case) {n m : ℕ} {M : Moments n} {c : Fin n} {M' : Moments m} {c' : Fin m} (el : Elsewhere k M c M' c')
    (h : M.amplitude ≠ 0) (h' : M'.amplitude ≠ 0) :
    ((Finsupp.single (⟨m, M', c'⟩ : Σ n, Moments n × Fin n) (1 : ℝ) - Finsupp.single (⟨n, M, c⟩ : Σ n, Moments n × Fin n) (1 : ℝ), 0) : _ × ℝ) ∈ equations := by
  suffices ∃ L, Fair L ∧ ∀ O : Occupant, Good O → (∀ p ∈ L, O.Again p.2) → rate O (whole Fin.val M') c'.val = rate O (whole Fin.val M) c.val by
    obtain ⟨L, f, l⟩ := this
    exact ⟨L, f, fun O G A => by simp [numbers, l O G A]⟩
  have iv : ∀ n, Function.Injective (Fin.val : Fin n → ℕ) := fun _ => Fin.val_injective
  have two : Fair [⟨n, whole Fin.val M⟩, ⟨m, whole Fin.val M'⟩] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨whole_proper (iv _) M, whole_left (iv _) h⟩
    · exact ⟨whole_proper (iv _) M', whole_left (iv _) h'⟩
  have pb : Proper ((Course.run M).ask c.val c) := ⟨trivial, run_new M _⟩
  have lb : Left ((Course.run M).ask c.val c) := (left_ask pb).2 (run_left h)
  have ib : c.val ∈ ids (act ((Course.run M).ask c.val c)) := Finset.mem_insert_self _ _
  have pq : Proper (askEach Fin.val ((Course.run M).ask c.val c) ((List.finRange n).erase c)) :=
    proper_each (iv _) _ _ (rest_nodup c) (OneDrawing.rest_is_new (iv _) M c) pb
  cases el with
  | done four T c free lv M =>
    refine ⟨_, two, fun O G A => ?_⟩
    have ne : T ≠ [] := by
      rintro rfl
      obtain ⟨N, pos, e⟩ := free
      have z : (N : ℂ) = 0 := by simpa [CoherentSum.matrix] using (congrFun (congrFun e c) c).symm
      exact pos.ne' (by exact_mod_cast z)
    have pt : Proper (((Course.run M).ask c.val c).ways T) := ⟨pb, ne, free⟩
    have pq' : Proper (askEach Fin.val (((Course.run M).ask c.val c).ways T) ((List.finRange n).erase c)) :=
      proper_each (iv _) _ _ (rest_nodup c) (by rw [ids_ways _ ne]; exact OneDrawing.rest_is_new (iv _) M c) pt
    have e2 : SameDrawing (act (((Course.run M).ask c.val c).ways T)) (act ((Course.run (T.onMoments M)).ask c.val c)) :=
      every_rule_is_calculated (((question_and_several (.run M) T ne c.val c lv).symm).trans ((several_run T ne M).ask c.val c))
    have s1 := first_then_rest (iv _) M c
    have s2 := (first_then_rest (iv _) (T.onMoments M) c).trans (each_same Fin.val ((List.finRange n).erase c) e2).symm
    rw [rate_same s1, rate_same s2]
    exact (rate_later G (later_each _ _ .now) (later_each _ _ (.ways T .now)) pq pq' lb
      ((again_same s1).1 (A ⟨n, whole Fin.val M⟩ (by simp))) ((again_same s2).1 (A ⟨n, whole Fin.val (T.onMoments M)⟩ (by simp))) ib).symm
  | round four M a c other there =>
    refine ⟨_, two, fun O G A => ?_⟩
    have e : SameDrawing (act (Course.run (Function.update M a (M a ++ [(true, true), (false, true), (false, false), (true, false)])))) (act (Course.run M)) :=
      every_rule_is_calculated (One.crossing M a there)
    exact rate_same (each_same Fin.val _ e) _
  | room M r c =>
    let M' : Moments (n + 1) := r.insertNth (α := fun _ => List State) [] M
    let ν : Fin (n + 1) → ℕ := fun s => if s = r.succAbove c then c.val else n + 1 + s.val
    have hν : Function.Injective ν := fun a b e => by
      have := c.isLt
      simp only [ν] at e
      split_ifs at e with x y y
      · rw [x, y]
      · omega
      · omega
      · exact Fin.ext (by omega)
    have νc : ν (r.succAbove c) = c.val := by simp [ν]
    obtain ⟨L, f, l⟩ := names hν (iv _) M' h' (r.succAbove c)
    refine ⟨[⟨n, whole Fin.val M⟩, ⟨n + 1, whole ν M'⟩] ++ L, fun p hp => ?_, fun O G A => ?_⟩
    · rcases List.mem_append.1 hp with hp | hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨whole_proper (iv _) M, whole_left (iv _) h⟩
        · exact ⟨whole_proper hν M', whole_left hν h'⟩
      · exact f p hp
    have nm := l O G fun p hp => A p (List.mem_append_right _ hp)
    have pr : Proper (((Course.run M).ask c.val c).room r) := pb
    have e2 : SameDrawing (act (((Course.run M).ask c.val c).room r)) (act ((Course.run M').ask (ν (r.succAbove c)) (r.succAbove c))) := by
      rw [νc]; exact every_rule_is_calculated (((One.order_room (.run M) r c.val c).symm).trans ((One.unvisited M r).ask c.val (r.succAbove c)))
    have fr : ∀ a ∈ (List.finRange (n + 1)).erase (r.succAbove c), ν a ∉ ids (act (((Course.run M).ask c.val c).room r)) := by
      rw [e2.1]; exact OneDrawing.rest_is_new hν M' (r.succAbove c)
    have pq' : Proper (askEach ν (((Course.run M).ask c.val c).room r) ((List.finRange (n + 1)).erase (r.succAbove c))) :=
      proper_each hν _ _ (rest_nodup _) fr pr
    have s1 := first_then_rest (iv _) M c
    have s2 := (first_then_rest hν M' (r.succAbove c)).trans (each_same ν ((List.finRange (n + 1)).erase (r.succAbove c)) e2).symm
    rw [← nm, νc, rate_same s1, rate_same s2]
    exact (rate_later G (later_each _ _ .now) (later_each _ _ (.room r .now)) pq pq' lb
      ((again_same s1).1 (A ⟨n, whole Fin.val M⟩ (by simp))) ((again_same s2).1 (A ⟨n + 1, whole ν M'⟩ (by simp))) ib).symm

/-! ## Born's rule for the position -/

/-- The Born shares satisfy the equations. -/
theorem squares_are_one : Exact fun {n} (M : Moments n) c => ‖M.amplitude c‖ ^ 2 / ∑ b, ‖M.amplitude b‖ ^ 2 := by
  obtain ⟨finds, N⟩ := Eighth.claim8.2.1
  have B : BornForStrips finds := (Eighth.claim8.1 finds).1 N
  refine ⟨fun M h => ?_, fun k n m M c M' c' el h h' => ?_⟩
  · rw [← Finset.sum_div]; exact div_self (sum_pos h).ne'
  · have a := (B M' h' c').sub (B M h c)
    exact sub_eq_zero.1 (tendsto_nhds_unique a (N k el h h'))

theorem the_square_is_one_of_them (M : Moments n) (h : M.amplitude ≠ 0) (c : Fin n) :
    ((Finsupp.single (⟨n, M, c⟩ : Σ n, Moments n × Fin n) (1 : ℝ), ‖M.amplitude c‖ ^ 2 / ∑ b, ‖M.amplitude b‖ ^ 2) : _ × ℝ) ∈ equations := by
  by_contra no
  obtain ⟨φ, ne, z⟩ := Submodule.exists_le_ker_of_notMem no
  let τ := φ (0, 1)
  let g : (Σ n, Moments n × Fin n) → ℝ := fun j => φ (Finsupp.single j 1, 0)
  have split : ∀ (a : (Σ n, Moments n × Fin n) →₀ ℝ) (r : ℝ), φ (a, r) = φ (a, 0) + r * τ := fun a r => by
    have : (a, r) = (a, (0 : ℝ)) + r • ((0 : (Σ n, Moments n × Fin n) →₀ ℝ), (1 : ℝ)) := by ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  have E : Exact fun {n} (M : Moments n) c => g ⟨n, M, c⟩ + (1 + τ) * (‖M.amplitude c‖ ^ 2 / ∑ b, ‖M.amplitude b‖ ^ 2) := by
    refine ⟨fun {n} M h => ?_, fun k n m M c M' c' el h h' => ?_⟩
    · have := z (they_make_one M h)
      rw [LinearMap.mem_ker, split] at this
      have s : φ (∑ c, Finsupp.single (⟨n, M, c⟩ : Σ n, Moments n × Fin n) (1 : ℝ), 0) = ∑ c, g ⟨n, M, c⟩ := by
        have : ((∑ c, Finsupp.single (⟨n, M, c⟩ : Σ n, Moments n × Fin n) (1 : ℝ), 0) : _ × ℝ)
            = ∑ c, (Finsupp.single (⟨n, M, c⟩ : Σ n, Moments n × Fin n) (1 : ℝ), (0 : ℝ)) := by
          ext <;> simp [Prod.fst_sum, Prod.snd_sum]
        rw [this, map_sum]
      rw [s] at this
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, squares_are_one.sum M h]; linarith
    · have := z (elsewhere_none k el h h')
      rw [LinearMap.mem_ker] at this
      have s : ((Finsupp.single (⟨m, M', c'⟩ : Σ n, Moments n × Fin n) (1 : ℝ) - Finsupp.single (⟨n, M, c⟩ : Σ n, Moments n × Fin n) (1 : ℝ), 0) : _ × ℝ)
          = (Finsupp.single ⟨m, M', c'⟩ 1, 0) - (Finsupp.single ⟨n, M, c⟩ 1, 0) := by ext <;> simp
      rw [s, map_sub] at this
      have q := squares_are_one.same k el h h'
      have w : g ⟨m, M', c'⟩ = g ⟨n, M, c⟩ := sub_eq_zero.1 this
      rw [w, q]
  have := exact_shares E M h c
  exact ne (by rw [split]; simp only [g] at this; linarith)

/-- **Born's rule for the position, for a finite occupant with the two properties.** For each run there is a finite
list of courses. An occupant that performs them again and again answers the question whether the system is at `c` with
yes exactly as often as the Born share of `c`, whatever is done and asked afterwards. -/
theorem born_for_a_finite_occupant (M : Moments n) (h : M.amplitude ≠ 0) (i : ℕ) (c : Fin n) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, Good O → (∀ p ∈ L, O.Again p.2) →
      ∀ {m : ℕ} (q : Course m), Later ((Course.run M).ask i c) q → Proper q → O.Again q →
        O.Comes q i (‖M.amplitude c‖ ^ 2 / ∑ b, ‖M.amplitude b‖ ^ 2) := by
  let ν : Fin n → ℕ := fun s => if s = c then i else i + 1 + s.val
  have hν : Function.Injective ν := fun a b e => by
    simp only [ν] at e
    split_ifs at e with x y y
    · rw [x, y]
    · omega
    · omega
    · exact Fin.ext (by omega)
  have νc : ν c = i := by simp [ν]
  obtain ⟨L, f, l⟩ := the_square_is_one_of_them M h c
  obtain ⟨K, g, k⟩ := names hν Fin.val_injective M h c
  refine ⟨[⟨n, whole ν M⟩] ++ (L ++ K), fun p hp => ?_, fun O G A m q hq pq aq => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · obtain rfl := List.mem_singleton.1 hp; exact ⟨whole_proper hν M, whole_left hν h⟩
    · exact (List.mem_append.1 hp).elim (f p) (g p)
  have a := l O G fun p hp => A p (List.mem_append_right _ (List.mem_append_left _ hp))
  have b := k O G fun p hp => A p (List.mem_append_right _ (List.mem_append_right _ hp))
  rw [Finsupp.linearCombination_single, one_smul] at a
  replace a : numbers O ⟨n, M, c⟩ = ‖M.amplitude c‖ ^ 2 / ∑ b, ‖M.amplitude b‖ ^ 2 := a
  have s1 := first_then_rest hν M c
  have pb : Proper ((Course.run M).ask (ν c) c) := ⟨trivial, run_new M _⟩
  have pr : Proper (askEach ν ((Course.run M).ask (ν c) c) ((List.finRange n).erase c)) :=
    proper_each hν _ _ (rest_nodup c) (OneDrawing.rest_is_new hν M c) pb
  rw [← νc] at hq ⊢
  have e := rate_later G (later_each _ _ .now) hq pr pq ((left_ask pb).2 (run_left h))
    ((again_same s1).1 (A ⟨n, whole ν M⟩ (by simp))) aq (Finset.mem_insert_self _ _ : ν c ∈ ids (act ((Course.run M).ask (ν c) c)))
  have r := comes_rate q (ν c) aq
  rw [← e, ← rate_same s1, b] at r
  rw [← a]; exact r

end Paper50.InMarks

open Paper50.InMarks in
#print axioms born_for_a_finite_occupant

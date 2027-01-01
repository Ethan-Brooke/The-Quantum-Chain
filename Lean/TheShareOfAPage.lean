/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import TwoInARow

/-!
# The relative frequency of a page

For an occupant of the foundation, `pageShare` is the relative frequency with which a course is performed with a page of
a given kind. It is a number of states divided by a number of states.

`Sure P` states that there is a finite list of courses such that `P` holds for every occupant of the foundation that
performs the courses of the list again and again. Finitely many such statements can be combined (`Sure.and`, `Sure.all`),
since finite lists can be joined.

* `sure_before`: what is done and asked later does not change the relative frequencies of the earlier pages.
* `sure_link`: two courses that can be continued to equal drawings have the same relative frequencies.
* `sure_name`: the name of a question is immaterial.
* `sure_add`: if a question is put at each strip in turn, the relative frequencies with a given earlier page add up to
  the relative frequency of that page.
-/

set_option autoImplicit false

open Matrix Complex Filter Topology

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several ids asks)
open Classical

variable {n m : ℕ} {O : Occupant}

/-- The relative frequency, among the performances of `p`, of a page with the property `Q`. -/
noncomputable def pageShare (O : Occupant) (p : Course n) (Q : Finset ℕ → Prop) : ℝ :=
  (Nat.card {x // O.Does p x ∧ Q (O.page x)} : ℝ) / Nat.card {x // O.Does p x}

theorem pageShare_is (W : AsWritten O) (p : Course n) (Q : Finset ℕ → Prop) (a : O.Again p) : PageIs O p Q (pageShare O p Q) := by
  have := O.finite
  have := Fintype.ofFinite O.X
  obtain ⟨back, count⟩ := once_in_a_round O.step O.start W.every
  have N0 : 0 < Fintype.card O.X := Fintype.card_pos_iff.2 ⟨O.start⟩
  have t1 := steady O.step O.start (fun x => decide (O.Does p x ∧ Q (O.page x))) N0 back
  have t2 := steady O.step O.start (fun x => decide (O.Does p x)) N0 back
  have z : ∀ P : O.X → Bool, moments O.step O.start P 0 = 0 := fun P => by simp [moments]
  rw [z, Nat.sub_zero, zero_add, count] at t1 t2
  have c : ∀ (P : O.X → Prop) [DecidablePred P], (Finset.univ.filter fun x => decide (P x) = true).card = Nat.card {x // P x} := fun P _ => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext x; simp
  rw [c] at t1 t2
  have some : (Nat.card {x // O.Does p x} : ℝ) ≠ 0 := by
    obtain ⟨s, -, hs⟩ := a 0
    have : 0 < Nat.card {x // O.Does p x} := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.2 ⟨⟨_, hs⟩⟩
    exact_mod_cast this.ne'
  have L1 : (Fintype.card O.X : ℝ) ≠ 0 := by exact_mod_cast N0.ne'
  have t := t1.div t2 (div_ne_zero some L1)
  rw [div_div_div_cancel_right₀ L1] at t
  unfold PageIs
  refine Tendsto.congr' ?_ t
  filter_upwards [eventually_gt_atTop 0] with T hT
  have T0 : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  exact div_div_div_cancel_right₀ T0 _ _

theorem pageShare_same {p q : Course n} (h : SameDrawing (act p) (act q)) (Q : Finset ℕ → Prop) : pageShare O p Q = pageShare O q Q := by
  unfold pageShare; rw [does_same h]

theorem pageShare_congr {p : Course n} {Q Q' : Finset ℕ → Prop} (h : ∀ x, O.Does p x → (Q (O.page x) ↔ Q' (O.page x))) : pageShare O p Q = pageShare O p Q' := by
  unfold pageShare
  rw [show (fun x => O.Does p x ∧ Q (O.page x)) = fun x => O.Does p x ∧ Q' (O.page x) from funext fun x => propext ⟨fun d => ⟨d.1, (h x d.1).1 d.2⟩, fun d => ⟨d.1, (h x d.1).2 d.2⟩⟩]

theorem pageShare_nonneg (p : Course n) (Q : Finset ℕ → Prop) : 0 ≤ pageShare O p Q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem pageShare_le_one (p : Course n) (Q : Finset ℕ → Prop) : pageShare O p Q ≤ 1 := by
  have := O.finite
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast Nat.card_le_card_of_injective (fun x : {x // O.Does p x ∧ Q (O.page x)} => (⟨x.1, x.2.1⟩ : {x // O.Does p x})) fun a b e => Subtype.ext (by simpa using e)

theorem pageShare_none {p : Course n} {Q : Finset ℕ → Prop} (h : ∀ x, O.Does p x → ¬ Q (O.page x)) : pageShare O p Q = 0 := by
  have : IsEmpty {x // O.Does p x ∧ Q (O.page x)} := ⟨fun x => h x.1 x.2.1 x.2.2⟩
  rw [pageShare, Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

/-- If exactly one of several properties holds, the relative frequencies add. -/
theorem pageShare_sum {ι : Type} [Fintype ι] (p : Course n) (Q : Finset ℕ → Prop) (R : ι → Finset ℕ → Prop)
    (h : ∀ x, O.Does p x → (Q (O.page x) ↔ ∃ i, R i (O.page x))) (one : ∀ x, O.Does p x → ∀ i j, R i (O.page x) → R j (O.page x) → i = j) :
    ∑ i, pageShare O p (R i) = pageShare O p Q := by
  have := O.finite
  have := Fintype.ofFinite O.X
  simp only [pageShare]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  have c : ∀ P : O.X → Prop, Nat.card {x // P x} = (Finset.univ.filter P).card := fun P => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [c]
  rw [← Finset.card_biUnion]
  · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, d, r⟩ => ⟨d, (h x d).2 ⟨i, r⟩⟩, fun ⟨d, q⟩ => by obtain ⟨i, r⟩ := (h x d).1 q; exact ⟨i, d, r⟩⟩
  · intro i _ j _ ij
    rw [Function.onFun, Finset.disjoint_left]
    intro x a b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at a b
    exact ij (one x a.1 i j a.2 b.2)

theorem page_in (W : AsWritten O) {p : Course n} (pp : Proper p) {x : O.X} (d : O.Does p x) : O.page x ⊆ ids (act p) := by
  obtain ⟨w, hw, e⟩ := W.question p x pp d
  rw [← e]; exact yes_in _ w hw

/-- What is done and asked later does not change the relative frequencies of the earlier pages, for two continuations
of one course. -/
theorem pageShare_later (W : AsWritten O) {m m' : ℕ} {b : Course n} {q : Course m} {q' : Course m'}
    (h : Later b q) (h' : Later b q') (p : Proper q) (p' : Proper q') (a : O.Again q) (a' : O.Again q') (T : Finset ℕ → Prop) :
    pageShare O q (fun Y => T (Y ∩ ids (act b))) = pageShare O q' fun Y => T (Y ∩ ids (act b)) := by
  have := O.finite
  obtain ⟨R, N, fR, fN, e, told, tells, does⟩ := W.pairs b
  have alone : ∀ {k : ℕ} (u : Course k), Later b u → Proper u → O.Again u →
      pageShare O u (fun Y => T (Y ∩ ids (act b))) = (Nat.card {r : R // T (told r)} : ℝ) / Nat.card R := by
    intro k u hu pu au
    obtain ⟨D, hD⟩ := does u hu pu
    have beg : ∀ x, O.Does u x → Begins O b x := fun x hx => ⟨k, u, hu, pu, au, hx⟩
    have tell : ∀ x : {x // Begins O b x}, T (O.page x.1 ∩ ids (act b)) ↔ T (told (e x).1) := fun x => by rw [← tells x]
    have e2 : {x // O.Does u x} ≃ R × {y : N // D y} :=
      { toFun := fun x => ⟨(e ⟨x.1, beg _ x.2⟩).1, (e ⟨x.1, beg _ x.2⟩).2, (hD _).1 x.2⟩
        invFun := fun y => ⟨(e.symm (y.1, y.2.1)).1, (hD _).2 (by rw [Equiv.apply_symm_apply]; exact y.2.2)⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => by ext <;> simp }
    have e1 : {x // O.Does u x ∧ T (O.page x ∩ ids (act b))} ≃ {r : R // T (told r)} × {y : N // D y} :=
      { toFun := fun x => ⟨⟨(e ⟨x.1, beg _ x.2.1⟩).1, (tell _).1 x.2.2⟩, (e ⟨x.1, beg _ x.2.1⟩).2, (hD _).1 x.2.1⟩
        invFun := fun y => ⟨(e.symm (y.1.1, y.2.1)).1, (hD _).2 (by rw [Equiv.apply_symm_apply]; exact y.2.2),
          (tell _).2 (by rw [Equiv.apply_symm_apply]; exact y.1.2)⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => by ext <;> simp }
    rw [pageShare, Nat.card_congr e1, Nat.card_congr e2, Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul]
    have D0 : (Nat.card {y : N // D y} : ℝ) ≠ 0 := by
      obtain ⟨s, -, hs⟩ := au 0
      have : Nonempty {y : N // D y} := ⟨(e2 ⟨_, hs⟩).2⟩
      exact_mod_cast (Nat.card_pos (α := {y : N // D y})).ne'
    exact mul_div_mul_right _ _ D0
  rw [alone q h p a, alone q' h' p' a']

/-- What is done and asked later does not change the relative frequencies of the earlier pages. -/
theorem pageShare_before (W : AsWritten O) {b : Course n} {q : Course m} (h : Later b q) (pb : Proper b) (p : Proper q) (ab : O.Again b) (a : O.Again q)
    (T : Finset ℕ → Prop) : pageShare O q (fun Y => T (Y ∩ ids (act b))) = pageShare O b T := by
  rw [pageShare_later W h .now p pb a ab T]
  exact pageShare_congr fun x d => by rw [Finset.inter_eq_left.2 (page_in W pb d)]

/-! ## Statements that hold for a finite list -/

/-- There is a finite list of courses such that `P` holds for every occupant of the foundation that performs them
again and again. -/
def Sure (P : Occupant → Prop) : Prop :=
  ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → P O

theorem Sure.mono {P Q : Occupant → Prop} (h : Sure P) (k : ∀ O, AsWritten O → P O → Q O) : Sure Q := by
  obtain ⟨L, f, l⟩ := h; exact ⟨L, f, fun O W a => k O W (l O W a)⟩
theorem Sure.and {P Q : Occupant → Prop} (h : Sure P) (k : Sure Q) : Sure fun O => P O ∧ Q O := by
  obtain ⟨L, f, l⟩ := h; obtain ⟨L', f', l'⟩ := k
  exact ⟨L ++ L', fun p hp => (List.mem_append.1 hp).elim (f p) (f' p), fun O W a =>
    ⟨l O W fun p hp => a p (List.mem_append_left _ hp), l' O W fun p hp => a p (List.mem_append_right _ hp)⟩⟩
theorem Sure.always {P : Occupant → Prop} (h : ∀ O, AsWritten O → P O) : Sure P := ⟨[], fun _ h => absurd h (by simp), fun O W _ => h O W⟩
theorem Sure.all {ι : Type} [Fintype ι] {P : ι → Occupant → Prop} (h : ∀ i, Sure (P i)) : Sure fun O => ∀ i, P i O := by
  choose L f l using h
  refine ⟨(Finset.univ : Finset ι).toList.flatMap L, fun p hp => ?_, fun O W a i => l i O W fun p hp => a p (List.mem_flatMap.2 ⟨i, by simp, hp⟩)⟩
  obtain ⟨i, -, h⟩ := List.mem_flatMap.1 hp; exact f i p h
theorem sure_again {p : Course n} (pp : Proper p) (l : Left p) : Sure fun O => O.Again p :=
  ⟨[⟨n, p⟩], fun q hq => by rw [List.mem_singleton.1 hq]; exact ⟨pp, l⟩, fun O _ a => a ⟨n, p⟩ (by simp)⟩

theorem proper_before {b : Course n} {q : Course m} (h : Later b q) : Proper q → Proper b := by
  induction h with
  | now => exact id
  | ways S _ ih => exact fun p => ih p.1
  | room r _ ih => exact fun p => ih p
  | ask k c _ ih => exact fun p => ih p.1

theorem sure_before {b : Course n} {q : Course m} (h : Later b q) (p : Proper q) (l : Left b) :
    Sure fun O => ∀ T : Finset ℕ → Prop, pageShare O q (fun Y => T (Y ∩ ids (act b))) = pageShare O b T :=
  ((sure_again (proper_before h p) l).and (sure_again p ((left_later h p).2 l))).mono fun _ W a T => pageShare_before W h (proper_before h p) p a.1 a.2 T

/-- Two courses that can be continued to equal drawings have the same relative frequencies. -/
theorem sure_link {k : ℕ} {b : Course n} {b' : Course m} {q q' : Course k} (h : Later b q) (h' : Later b' q') (p : Proper q) (p' : Proper q')
    (s : SameDrawing (act q) (act q')) (i : ids (act b) = ids (act b')) (l : Left b) (l' : Left b') :
    Sure fun O => ∀ T : Finset ℕ → Prop, pageShare O b T = pageShare O b' T :=
  ((sure_before h p l).and (sure_before h' p' l')).mono fun _ _ a T => by
    rw [← a.1 T, ← a.2 T, pageShare_same s, i]

/-- The name of a question is immaterial. -/
theorem sure_name {p : Course n} (pp : Proper p) (l : Left p) {k k' : ℕ} (hk : k ∉ ids (act p)) (hk' : k' ∉ ids (act p)) (ne : k ≠ k') (c : Fin n)
    {Y : Finset ℕ} (hY : Y ⊆ ids (act p)) : Sure fun O => pageShare O (p.ask k c) (fun Z => Z = insert k Y) = pageShare O (p.ask k' c) fun Z => Z = insert k' Y := by
  have q1 : Proper ((p.ask k c).ask k' c) := ⟨⟨pp, hk⟩, by simp [act, ids, hk', ne.symm]⟩
  have q2 : Proper ((p.ask k' c).ask k c) := ⟨⟨pp, hk'⟩, by simp [act, ids, hk, ne]⟩
  have s : SameDrawing (act ((p.ask k c).ask k' c)) (act ((p.ask k' c).ask k c)) := by
    refine ⟨Finset.insert_comm _ _ _, ?_⟩
    have : draw (act ((p.ask k c).ask k' c)) = draw (act ((p.ask k' c).ask k c)) := by
      simp only [act, draw, List.map_map]
      refine List.map_congr_left fun w _ => ?_
      by_cases h : w.strip = c <;> simp [askWay, h, Finset.insert_comm]
    rw [this]; exact .refl _
  refine ((sure_before (.ask k' c .now) q1 ((left_later (.ask k c .now) q1.1).2 l)).and
    (sure_before (.ask k c .now) q2 ((left_later (.ask k' c .now) q2.1).2 l))).mono fun O W a => ?_
  rw [← a.1 fun Z => Z = insert k Y, ← a.2 fun Z => Z = insert k' Y, ← pageShare_same s]
  refine pageShare_congr fun x d => ?_
  obtain ⟨w, hw, e⟩ := W.question _ x q1 d
  simp only [act, draw, List.map_map, List.mem_map] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  have vi := yes_in _ v hv
  have nk : k ∉ v.yes := fun h => hk (vi h)
  have nk' : k' ∉ v.yes := fun h => hk' (vi h)
  have yk : k ∉ Y := fun h => hk (hY h)
  have yk' : k' ∉ Y := fun h => hk' (hY h)
  have cut : ∀ {j : ℕ}, j ∉ v.yes → j ∉ Y → (insert j v.yes = insert j Y ↔ v.yes = Y) := fun {j} a b =>
    ⟨fun h => by rw [← Finset.erase_insert a, h, Finset.erase_insert b], fun h => by rw [h]⟩
  rw [← e]
  simp only [act, ids]
  by_cases h : v.strip = c
  · have e1 : insert k' (insert k v.yes) ∩ insert k (ids (act p)) = insert k v.yes := by
      rw [Finset.insert_inter_of_notMem (by simp [hk', ne.symm]), ← Finset.insert_inter_distrib, Finset.inter_eq_left.2 vi]
    have e2 : insert k' (insert k v.yes) ∩ insert k' (ids (act p)) = insert k' v.yes := by
      rw [Finset.insert_comm, Finset.insert_inter_of_notMem (by simp [hk, ne]), ← Finset.insert_inter_distrib, Finset.inter_eq_left.2 vi]
    simp only [Function.comp, askWay, h, if_true]
    rw [e1, e2, cut nk yk, cut nk' yk']
  · have f1 : ∀ j, j ∉ v.yes → ¬ v.yes ∩ insert j (ids (act p)) = insert j Y := fun j hj e =>
      hj (Finset.mem_inter.1 (e ▸ Finset.mem_insert_self j Y)).1
    simp only [Function.comp, askWay, h, if_false]
    exact ⟨fun h => absurd h (f1 k nk), fun h => absurd h (f1 k' nk')⟩

/-- **The relative frequencies at the strips add up.** -/
theorem sure_add {p : Course n} (pp : Proper p) (l : Left p) {k : ℕ} (hk : k ∉ ids (act p)) {Y : Finset ℕ} (hY : Y ⊆ ids (act p)) :
    Sure fun O => ∑ c, pageShare O (p.ask k c) (fun Z => Z = insert k Y) = pageShare O p fun Z => Z = Y := by
  let I := ids (act p)
  let B : ℕ := (insert k I).sup id + 1
  let ν : Fin n → ℕ := fun c => B + c
  have big : ∀ c, ∀ j ∈ insert k I, j < ν c := fun c j hj => by
    have : j ≤ (insert k I).sup id := Finset.le_sup (f := id) hj
    show j < (insert k I).sup id + 1 + c; omega
  have new : ∀ c, ν c ∉ I := fun c h => (big c _ (Finset.mem_insert_of_mem h)).false
  have nek : ∀ c, k ≠ ν c := fun c => (big c _ (Finset.mem_insert_self _ _)).ne
  have inj : Function.Injective ν := fun a b h => Fin.ext (Nat.add_left_cancel h)
  let E : Course n := askEach ν p (List.finRange n)
  have pE : Proper E := proper_each inj _ _ (List.nodup_finRange n) (fun c _ => new c) pp
  have dE : draw (act E) = (draw (act p)).map (askAll ν) := by
    show draw (act (askEach ν p _)) = _
    rw [act_each, draw_asks]; exact List.map_congr_left fun w _ => by simp
  let F : Fin n → Course n := fun c => askEach ν (p.ask (ν c) c) ((List.finRange n).erase c)
  have pF : ∀ c, Proper (F c) := fun c => by
    refine proper_each inj _ _ ((List.nodup_finRange n).erase c) (fun d hd => ?_) ⟨pp, new c⟩
    have : d ≠ c := ((List.nodup_finRange n).mem_erase_iff.1 hd).1
    simp only [act, ids, Finset.mem_insert, not_or]
    exact ⟨fun e => this (inj e), new d⟩
  have sF : ∀ c, SameDrawing (act (F c)) (act E) := fun c => by
    have perm : (c :: (List.finRange n).erase c).Perm (List.finRange n) := (List.perm_cons_erase (List.mem_finRange c)).symm
    have e : act (F c) = asks ν (act p) (c :: (List.finRange n).erase c) := by show act (askEach ν _ _) = _; rw [act_each]; rfl
    have e' : act E = asks ν (act p) (List.finRange n) := act_each _ _ _
    rw [e, e']
    refine ⟨by rw [ids_asks, ids_asks, List.toFinset_eq_of_perm _ _ (perm.map ν)], ?_⟩
    rw [draw_asks, draw_asks]
    have : (fun w : Way n => if w.strip ∈ c :: (List.finRange n).erase c then askAll ν w else w) = fun w => if w.strip ∈ List.finRange n then askAll ν w else w := by
      funext w; simp only [perm.mem_iff]
    rw [this]; exact .refl _
  have lF : ∀ c, Left (p.ask (ν c) c) := fun c => (left_later (q := p.ask (ν c) c) (.ask (ν c) c .now) ⟨pp, new c⟩).2 l
  refine ((Sure.all fun c : Fin n => (sure_name pp l hk (new c) (nek c) c hY).and (sure_before (later_each ν _ .now) (pF c) (lF c))).and
    (sure_before (later_each ν _ .now) pE l)).mono fun O W a => ?_
  rw [← a.2 fun Z => Z = Y]
  rw [← pageShare_sum E _ fun (c : Fin n) (Z : Finset ℕ) => Z ∩ ids (act (p.ask (ν c) c)) = insert (ν c) Y]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [(a.1 c).1, ← (a.1 c).2 fun Z => Z = insert (ν c) Y]
    exact pageShare_same (sF c) _
  all_goals
    intro x d
    obtain ⟨w, hw, e⟩ := W.question _ x pE d
    rw [dE] at hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    have vi := yes_in _ v hv
    have key : ∀ c, O.page x ∩ ids (act (p.ask (ν c) c)) = insert (ν c) Y ↔ v.strip = c ∧ v.yes = Y := fun c => by
      rw [← e]
      show insert (ν v.strip) v.yes ∩ insert (ν c) I = _ ↔ _
      by_cases h : v.strip = c
      · rw [h, ← Finset.insert_inter_distrib, Finset.inter_eq_left.2 vi]
        have n1 : ν c ∉ v.yes := fun h => new c (vi h)
        have n2 : ν c ∉ Y := fun h => new c (hY h)
        exact ⟨fun h => ⟨rfl, by rw [← Finset.erase_insert n1, h, Finset.erase_insert n2]⟩, fun h => by rw [h.2]⟩
      · have : ν v.strip ∉ insert (ν c) I := by
          simp only [Finset.mem_insert, not_or]; exact ⟨fun e => h (inj e), new _⟩
        rw [Finset.insert_inter_of_notMem this]
        exact ⟨fun e => absurd (vi (Finset.mem_inter.1 (e ▸ Finset.mem_insert_self (ν c) Y)).1) (new c), fun e => absurd e.1 h⟩
  · have : O.page x ∩ ids (act p) = v.yes := by
      rw [← e]; show insert (ν v.strip) v.yes ∩ I = _
      rw [Finset.insert_inter_of_notMem (new _), Finset.inter_eq_left.2 vi]
    rw [this]; simp only [key]
    exact ⟨fun h => ⟨v.strip, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  · intro c c' h h'
    exact ((key c).1 h).1.symm.trans ((key c').1 h').1

end Paper50.InMarks

open Paper50.InMarks in
#print axioms sure_add

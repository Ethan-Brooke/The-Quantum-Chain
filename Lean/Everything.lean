/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import AnOccupantForEveryList

/-!
# The meaning of "everything"

The line of the foundation says that the occupant is everything. This file compares two readings of the word.

**The weak reading is not sufficient.** Suppose only that every state occurs again and again, that every answer with a
nonzero amount occurs, and that only what is drawn is written. Then the squares do not follow. For every finite list of
proper courses with a nonzero total there is such an occupant that performs them all and has the relative frequency one
half where the Born share is one fifth (`every_answer_comes`, `the_word_is_needed`).

**The reading of the foundation is sufficient.** How the occupant stands and what it does next are two aspects of it, and
each goes with each (`EveryPair`). It follows that the relative frequency of an answer does not depend on what is asked
later (`every_pair_gives_the_second_line`), and hence Born's rule for the position (`born_from_everything`,
`where_it_is`).

`EveryPair` and `ThePage` are stated here for courses with a nonzero total. `ThePageAsWritten.lean` removes this
condition.
-/

set_option autoImplicit false

section
open Matrix Complex Filter Topology

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several One ids asks)
open Classical

variable {n : ℕ}

/-! ## The weak reading is not sufficient -/

theorem two_amplitudes : oneAndTwo.amplitude 0 ≠ 0 ∧ oneAndTwo.amplitude 1 ≠ 0 := by
  have h := one_third_and_one_fifth.2.2
  rw [Fin.sum_univ_two] at h
  constructor
  · intro z; rw [z] at h; norm_num at h
  · intro z
    rw [z, norm_zero, zero_pow two_ne_zero, add_zero] at h
    by_cases y : ‖oneAndTwo.amplitude 0‖ ^ 2 = 0
    · rw [y] at h; norm_num at h
    · rw [div_self y] at h; norm_num at h

/-- The pages with a nonzero amount. -/
noncomputable def live_pages (w : Σ n, Course n) : Finset (Finset ℕ) := (ids (act w.2)).powerset.filter fun Y => amount (draw (act w.2)) Y ≠ 0

theorem live_same {w v : Σ n, Course n} (h : Alike w v) : live_pages w = live_pages v := by
  obtain ⟨n, p⟩ := w; obtain ⟨m, u⟩ := v
  obtain ⟨q, e, k⟩ := h
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
  obtain rfl := eq_of_heq e
  unfold live_pages
  rw [k.1]; congr 1; funext Y; rw [amount_calc k.2]

theorem live_two : live_pages ⟨2, whole Fin.val oneAndTwo⟩ = {{0}, {1}} := by
  ext Y
  simp only [live_pages, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨w, hw, rfl⟩ := a_way_there h
    rw [whole, act_each, draw_asks] at hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    have : v.yes = ∅ := Finset.subset_empty.1 (yes_in (Act.run oneAndTwo) v hv)
    have e : (if v.strip ∈ List.finRange 2 then askAll Fin.val v else v).yes = {v.strip.val} := by simp [askAll, this]
    rw [e]
    have lt := v.strip.isLt
    have two : v.strip.val = 0 ∨ v.strip.val = 1 := by omega
    rcases two with h | h <;> simp [h]
  · rintro (rfl | rfl)
    · exact ⟨Finset.singleton_subset_iff.2 (whole_ids Fin.val oneAndTwo 0), amount_whole oneAndTwo 0 two_amplitudes.1⟩
    · exact ⟨Finset.singleton_subset_iff.2 (whole_ids Fin.val oneAndTwo 1), amount_whole oneAndTwo 1 two_amplitudes.2⟩

/-- **The weak reading is not sufficient.** There is a finite occupant that performs every course of a given list of
proper courses with a nonzero total, in which every state occurs again and again, every answer with a nonzero amount
occurs, and only what is drawn is written. After one run its relative frequency is one half where the Born share is
one fifth. -/
theorem every_answer_comes (L : List (Σ n, Course n)) (f : Fair L) : ∃ O : Occupant, Drawn O ∧
    (∀ x T, ∃ s, T ≤ s ∧ at_time O.step O.start s = x) ∧
    (∀ {n : ℕ} (p : Course n), O.Again p → ∀ Y, amount (draw (act p)) Y ≠ 0 → ∃ x, O.Does p x ∧ O.page x = Y) ∧
    (∀ p ∈ L, O.Again p.2) ∧ O.Again (whole Fin.val oneAndTwo) ∧ O.Comes (whole Fin.val oneAndTwo) 0 (1 / 2) ∧
    ‖oneAndTwo.amplitude 0‖ ^ 2 / ∑ b, ‖oneAndTwo.amplitude b‖ ^ 2 = 1 / 5 := by
  let K : List (Σ n, Course n) := ⟨2, whole Fin.val oneAndTwo⟩ :: L
  have fK : Fair K := fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨whole_proper Fin.val_injective _, whole_left Fin.val_injective one_third_and_one_fifth.1⟩
    · exact f p hp
  let ι : Type := Σ a : Fin K.length, live_pages (K.get a)
  let E : ι → (Σ n, Course n) × Finset ℕ := fun t => (K.get t.1, t.2.1)
  have some : ∀ a : Fin K.length, (live_pages (K.get a)).Nonempty := by
    intro a
    by_contra no
    refine (fK _ (K.get_mem a)).2 ?_
    show total _ = 0
    rw [total]
    refine Finset.sum_eq_zero fun Y hY => ?_
    by_contra y
    exact no ⟨Y, Finset.mem_filter.2 ⟨hY, y⟩⟩
  have : Nonempty ι := by obtain ⟨Y, hY⟩ := some ⟨0, by simp [K]⟩; exact ⟨⟨_, Y, hY⟩⟩
  have again : ∀ a : Fin K.length, (goes_round_all E).Again (K.get a).2 := fun a => by
    obtain ⟨Y, hY⟩ := some a
    exact (again_round E _).2 ⟨⟨a, Y, hY⟩, (K.get a).2, rfl, rfl, .refl _⟩
  have ag : ∀ p ∈ K, (goes_round_all E).Again p.2 := fun p hp => by obtain ⟨a, rfl⟩ := List.get_of_mem hp; exact again a
  have aw := ag _ (List.mem_cons_self : (⟨2, whole Fin.val oneAndTwo⟩ : Σ n, Course n) ∈ K)
  refine ⟨goes_round_all E, ?_, ?_, ?_, fun p hp => ag p (List.mem_cons_of_mem _ hp), aw, ?_, one_third_and_one_fifth.2.2⟩
  · intro n p x _ _ d
    obtain ⟨t, rfl⟩ := (Fintype.equivFin ι).surjective x
    rw [does_round] at d
    rw [page_round]
    apply a_way_there
    have mem : t.2.1 ∈ live_pages ⟨n, p⟩ := by rw [← live_same (w := K.get t.1) (v := ⟨n, p⟩) d]; exact t.2.2
    exact (Finset.mem_filter.1 mem).2
  · intro (x : Fin (Fintype.card ι)) T
    refine ⟨x.val + Fintype.card ι * T, ?_, ?_⟩
    · nlinarith [Fintype.card_pos (α := ι)]
    · rw [at_time_round]
      exact Fin.ext (by
        show (x.val + Fintype.card ι * T) % Fintype.card ι = x.val
        rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt x.isLt)
  · intro n p ap Y hY
    obtain ⟨t, ht⟩ := (again_round E p).1 ap
    have mem : Y ∈ live_pages (K.get t.1) := by
      rw [live_same (w := K.get t.1) (v := ⟨n, p⟩) ht]
      obtain ⟨w, hw, e⟩ := a_way_there hY
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (e ▸ yes_in _ w hw), hY⟩
    refine ⟨Fintype.equivFin ι ⟨t.1, Y, mem⟩, (does_round E p _).2 ht, ?_⟩
    rw [page_round]
  · have h := comes_round_all E (whole Fin.val oneAndTwo) 0 aw
    let P : Fin K.length → Prop := fun a => Alike (K.get a) ⟨2, whole Fin.val oneAndTwo⟩
    have count : ∀ Q : Finset ℕ → Prop, ((Finset.univ.filter fun t : ι => Is E (whole Fin.val oneAndTwo) t ∧ Q (E t).2).card : ℝ)
        = (Finset.univ.filter P).card * (({{0}, {1}} : Finset (Finset ℕ)).filter Q).card := by
      intro Q
      rw [Finset.card_filter, Fintype.sum_sigma, Finset.card_filter P, ← Nat.cast_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases k : P a
      · have k' : ∀ s, Is E (whole Fin.val oneAndTwo) ⟨a, s⟩ := fun s => k
        rw [if_pos k, one_mul, ← live_two, ← live_same k, Finset.card_filter,
          ← Finset.sum_coe_sort (live_pages (K.get a)) fun Y => if Q Y then 1 else 0]
        exact Finset.sum_congr rfl fun Y _ => by simp only [k', true_and]; rfl
      · have k' : ∀ s, ¬ Is E (whole Fin.val oneAndTwo) ⟨a, s⟩ := fun s => k
        rw [if_neg k, zero_mul]; exact Finset.sum_eq_zero fun Y _ => if_neg fun q => k' _ q.1
    have c1 := count fun Y => 0 ∈ Y
    have c2 := count fun _ => True
    simp only [and_true] at c2
    have ne : ({0} : Finset ℕ) ≠ {1} := by decide
    have d1 : (({{0}, {1}} : Finset (Finset ℕ)).filter fun Y => 0 ∈ Y).card = 1 := by
      rw [Finset.filter_insert, if_pos (by simp), Finset.filter_singleton, if_neg (by simp)]; rfl
    have d2 : (({{0}, {1}} : Finset (Finset ℕ)).filter fun _ => True).card = 2 := by
      rw [Finset.filter_true]; exact Finset.card_pair ne
    replace c1 := c1.trans (b := _) (c := ((Finset.univ.filter P).card : ℝ) * ((1 : ℕ) : ℝ)) (by congr 2; convert d1)
    replace c2 := c2.trans (b := _) (c := ((Finset.univ.filter P).card : ℝ) * ((2 : ℕ) : ℝ)) (by congr 2; convert d2)
    have p0 : ((Finset.univ.filter P).card : ℝ) ≠ 0 := by
      have : 0 < (Finset.univ.filter P).card := Finset.card_pos.2 ⟨⟨0, by simp [K]⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Alike.refl _⟩⟩
      exact_mod_cast this.ne'
    have r : ((Finset.univ.filter fun t : ι => Is E (whole Fin.val oneAndTwo) t ∧ 0 ∈ (E t).2).card : ℝ) /
        (Finset.univ.filter fun t : ι => Is E (whole Fin.val oneAndTwo) t).card = 1 / 2 := by
      have s1 : ((Finset.univ.filter fun t : ι => Is E (whole Fin.val oneAndTwo) t ∧ 0 ∈ (E t).2).card : ℝ) = (Finset.univ.filter P).card * ((1 : ℕ) : ℝ) := by convert c1
      have s2 : ((Finset.univ.filter fun t : ι => Is E (whole Fin.val oneAndTwo) t).card : ℝ) = (Finset.univ.filter P).card * ((2 : ℕ) : ℝ) := by convert c2
      rw [s1, s2]; push_cast; field_simp
    have lim : ∀ {a b : ℝ}, (goes_round_all E).Comes (whole Fin.val oneAndTwo) 0 a → a = b → (goes_round_all E).Comes (whole Fin.val oneAndTwo) 0 b := fun h e => e ▸ h
    exact lim h (by convert r)

/-! ## Each goes with each -/

/-- **Each goes with each.** Every state occurs again and again. For every beginning `b` with a nonzero total, the
states correspond one to one to the pairs of an element of `R` and an element of `N`. The first determines the answers
already given, and the second determines what is done next. -/
structure EveryPair (O : Occupant) : Prop where
  every : ∀ x T, ∃ s, T ≤ s ∧ at_time O.step O.start s = x
  pairs : ∀ {n : ℕ} (b : Course n), Left b → ∃ (R N : Type) (_ : Finite R) (_ : Finite N) (e : {x // Begins O b x} ≃ R × N) (told : R → Finset ℕ),
    (∀ x, O.page x.1 ∩ ids (act b) = told (e x).1) ∧
    ∀ {m : ℕ} (q : Course m), Later b q → Proper q → ∃ D : N → Prop, ∀ x, O.Does q x.1 ↔ D (e x).2

/-- A relative frequency is a number of states divided by a number of states. -/
theorem often_is_states {O : Occupant} [Fintype O.X] (every : ∀ x T, ∃ s, T ≤ s ∧ at_time O.step O.start s = x) (u : Course n) (i : ℕ)
    (au : O.Again u) : O.Comes u i ((Nat.card {x // O.Does u x ∧ i ∈ O.page x} : ℝ) / Nat.card {x // O.Does u x}) := by
  obtain ⟨back, count⟩ := once_in_a_round O.step O.start every
  have N0 : 0 < Fintype.card O.X := Fintype.card_pos_iff.2 ⟨O.start⟩
  have t1 := steady O.step O.start (fun x => decide (O.Does u x ∧ i ∈ O.page x)) N0 back
  have t2 := steady O.step O.start (fun x => decide (O.Does u x)) N0 back
  have z : ∀ P : O.X → Bool, moments O.step O.start P 0 = 0 := fun P => by simp [moments]
  rw [z, Nat.sub_zero, zero_add, count] at t1 t2
  have c : ∀ (P : O.X → Prop) [DecidablePred P], (Finset.univ.filter fun x => decide (P x) = true).card = Nat.card {x // P x} := fun P _ => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext x; simp
  rw [c] at t1 t2
  have some : (Nat.card {x // O.Does u x} : ℝ) ≠ 0 := by
    obtain ⟨s, -, hs⟩ := au 0
    have : 0 < Nat.card {x // O.Does u x} := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.2 ⟨⟨_, hs⟩⟩
    exact_mod_cast this.ne'
  have L1 : (Fintype.card O.X : ℝ) ≠ 0 := by exact_mod_cast N0.ne'
  have t := t1.div t2 (div_ne_zero some L1)
  rw [div_div_div_cancel_right₀ L1] at t
  unfold Occupant.Comes
  refine Tendsto.congr' ?_ t
  filter_upwards [eventually_gt_atTop 0] with T hT
  have T0 : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  exact div_div_div_cancel_right₀ T0 _ _

/-- **The relative frequency of an answer does not depend on what is asked later.** -/
theorem every_pair_gives_the_second_line {O : Occupant} (d : Drawn O) (P : EveryPair O) : Good O := by
  refine ⟨d, ?_⟩
  intro n m m' b q q' h h' p p' l a a' i hi r c
  have := O.finite
  have := Fintype.ofFinite O.X
  obtain ⟨R, N, fR, fN, e, told, tells, does⟩ := P.pairs b l
  -- the frequency depends on the first component only
  have alone : ∀ {k : ℕ} (u : Course k), Later b u → Proper u → O.Again u →
      (Nat.card {x // O.Does u x ∧ i ∈ O.page x} : ℝ) / Nat.card {x // O.Does u x} = (Nat.card {r : R // i ∈ told r} : ℝ) / Nat.card R := by
    intro k u hu pu au
    obtain ⟨D, hD⟩ := does u hu pu
    have beg : ∀ x, O.Does u x → Begins O b x := fun x hx => ⟨k, u, hu, pu, au, hx⟩
    have tell : ∀ x : {x // Begins O b x}, i ∈ O.page x.1 ↔ i ∈ told (e x).1 := fun x => by
      rw [← tells x, Finset.mem_inter, and_iff_left hi]
    have e2 : {x // O.Does u x} ≃ R × {y : N // D y} :=
      { toFun := fun x => ⟨(e ⟨x.1, beg _ x.2⟩).1, (e ⟨x.1, beg _ x.2⟩).2, (hD _).1 x.2⟩
        invFun := fun y => ⟨(e.symm (y.1, y.2.1)).1, (hD _).2 (by rw [Equiv.apply_symm_apply]; exact y.2.2)⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => by ext <;> simp }
    have e1 : {x // O.Does u x ∧ i ∈ O.page x} ≃ {r : R // i ∈ told r} × {y : N // D y} :=
      { toFun := fun x => ⟨⟨(e ⟨x.1, beg _ x.2.1⟩).1, (tell _).1 x.2.2⟩, (e ⟨x.1, beg _ x.2.1⟩).2, (hD _).1 x.2.1⟩
        invFun := fun y => ⟨(e.symm (y.1.1, y.2.1)).1, (hD _).2 (by rw [Equiv.apply_symm_apply]; exact y.2.2),
          (tell _).2 (by rw [Equiv.apply_symm_apply]; exact y.1.2)⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => by ext <;> simp }
    rw [Nat.card_congr e1, Nat.card_congr e2, Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul]
    have D0 : (Nat.card {y : N // D y} : ℝ) ≠ 0 := by
      obtain ⟨s, -, hs⟩ := au 0
      have : Nonempty {y : N // D y} := ⟨(e2 ⟨_, hs⟩).2⟩
      exact_mod_cast (Nat.card_pos (α := {y : N // D y})).ne'
    exact mul_div_mul_right _ _ D0
  have c' := often_is_states P.every q i a
  rw [tendsto_nhds_unique c c', alone q h p a, ← alone q' h' p' a']
  exact often_is_states P.every q' i a'

/-- **Born's rule for the position, from the two properties.** -/
theorem born_from_everything (M : Moments n) (h : M.amplitude ≠ 0) (i : ℕ) (c : Fin n) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, Drawn O → EveryPair O → (∀ p ∈ L, O.Again p.2) →
      ∀ {m : ℕ} (q : Course m), Later ((Course.run M).ask i c) q → Proper q → O.Again q →
        O.Comes q i (‖M.amplitude c‖ ^ 2 / ∑ b, ‖M.amplitude b‖ ^ 2) := by
  obtain ⟨L, f, l⟩ := born_for_a_finite_occupant M h i c
  exact ⟨L, f, fun O d N A => l O (every_pair_gives_the_second_line d N) A⟩

/-! ## The intermediate form implies this one -/

theorem one_thing_at_a_time {O : Occupant} {m m' : ℕ} {q : Course m} {q' : Course m'} {x : O.X} (h : O.Does q x) (h' : O.Does q' x) :
    {y | O.Does q y} = {y | O.Does q' y} := by
  obtain ⟨u, e, k⟩ := h
  obtain ⟨u', e', k'⟩ := h'
  obtain ⟨rfl, e2⟩ := Sigma.mk.inj_iff.1 (e.symm.trans e')
  obtain rfl := eq_of_heq e2
  ext y; exact iff_of_eq (congrFun (does_same (k.symm.trans k')) y)

/-- The intermediate form of `AnOccupantForEveryList.lean` implies this one. -/
theorem every_pair_of_nothing_left_out {O : Occupant} (P : NothingLeftOut O) : EveryPair O := by
  refine ⟨P.every, fun {n} b l => ?_⟩
  have := O.finite
  by_cases some : ∃ (m : ℕ) (q : Course m), Later b q ∧ Proper q ∧ O.Again q
  swap
  · have no : ∀ x, ¬ Begins O b x := fun x ⟨m, q, a, p, g, _⟩ => some ⟨m, q, a, p, g⟩
    exact ⟨PEmpty, PUnit, inferInstance, inferInstance,
      { toFun := fun x => absurd x.2 (no _), invFun := fun y => y.1.elim, left_inv := fun x => absurd x.2 (no _), right_inv := fun y => y.1.elim },
      fun r => r.elim, fun x => absurd x.2 (no _), fun q _ _ => ⟨fun _ => True, fun x => absurd x.2 (no _)⟩⟩
  obtain ⟨m0, q0, h0, p0, a0⟩ := some
  let N : Type := {S : Set O.X // ∃ (m : ℕ) (q : Course m), Later b q ∧ Proper q ∧ O.Again q ∧ S = {x | O.Does q x}}
  let R : Type := {x // O.Does q0 x}
  have ex : ∀ S : N, ∃ e : {x // x ∈ S.1} ≃ R, ∀ x, ∀ i ∈ ids (act b), i ∈ O.page (e x).1 ↔ i ∈ O.page x.1 := by
    rintro ⟨S, m, q, h, p, a, rfl⟩
    exact P.goes_with b q q0 h h0 p p0 l a a0
  choose ex keeps using ex
  let join : (Σ S : N, {x // x ∈ S.1}) → {x // Begins O b x} := fun t => ⟨t.2.1, by
    obtain ⟨⟨S, m, q, h, p, a, rfl⟩, x, hx⟩ := t; exact ⟨m, q, h, p, a, hx⟩⟩
  have jb : Function.Bijective join := by
    constructor
    · rintro ⟨S, x, hx⟩ ⟨S', x', hx'⟩ e
      obtain rfl : x = x' := congrArg Subtype.val e
      have : S = S' := by
        obtain ⟨S, m, q, h, p, a, rfl⟩ := S
        obtain ⟨S', m', q', h', p', a', rfl⟩ := S'
        exact Subtype.ext (one_thing_at_a_time hx hx')
      subst this; rfl
    · rintro ⟨x, m, q, h, p, a, hx⟩
      exact ⟨⟨⟨_, m, q, h, p, a, rfl⟩, x, hx⟩, rfl⟩
  let e : {x // Begins O b x} ≃ R × N :=
    (Equiv.ofBijective join jb).symm.trans ((Equiv.sigmaCongrRight ex).trans ((Equiv.sigmaEquivProd N R).trans (Equiv.prodComm N R)))
  have at_join : ∀ t, e (join t) = ((ex t.1 t.2), t.1) := fun t => by
    have : (Equiv.ofBijective join jb).symm (join t) = t := (Equiv.ofBijective join jb).symm_apply_apply t
    simp only [e, Equiv.trans_apply, this]; rfl
  refine ⟨R, N, inferInstance, inferInstance, e, fun r => O.page r.1 ∩ ids (act b), fun x => ?_, fun {m} q hq pq => ⟨fun S => S.1 = {y | O.Does q y}, fun x => ?_⟩⟩
  · obtain ⟨t, rfl⟩ := jb.2 x
    rw [at_join]
    ext i
    simp only [Finset.mem_inter]
    exact and_congr_left fun hi => (keeps t.1 t.2 i hi).symm
  · obtain ⟨t, rfl⟩ := jb.2 x
    rw [at_join]
    obtain ⟨⟨S, m', q', h, p, a, rfl⟩, x, hx⟩ := t
    exact ⟨fun k => one_thing_at_a_time hx k, fun k => (k ▸ hx : x ∈ {y | O.Does q y})⟩

end Paper50.InMarks
end

section
namespace Paper50.InMarks
open Paper50.OneDrawing (ids)

variable {n : ℕ}

/-- The content of the line, for courses with a nonzero total. -/
structure ThePage (O : Occupant) : Prop where
  /-- A question that is put is answered, and the answers together are those of one way that is drawn. -/
  question : Drawn O
  /-- Nothing is left out: how the occupant stands and what it does next each go with each, and every state occurs
  again and again. -/
  everything : EveryPair O

theorem one_how_often (O : Occupant) (p : Course n) (i : ℕ) (a : O.Again p) : ∃! r, O.Comes p i r := fixed_by_what_it_does O p i a

theorem the_other_places (k : Case) {m : ℕ} {M : Moments n} {c : Fin n} {M' : Moments m} {c' : Fin m} (el : Elsewhere k M c M' c')
    (h : M.amplitude ≠ 0) (h' : M'.amplitude ≠ 0) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, ThePage O → (∀ p ∈ L, O.Again p.2) → O.Again (whole Fin.val M) → O.Again (whole Fin.val M') →
      ∀ r, O.Comes (whole Fin.val M) c.val r → O.Comes (whole Fin.val M') c'.val r := by
  obtain ⟨L, f, l⟩ := elsewhere_none k el h h'
  refine ⟨L, f, fun O P A a a' r hr => ?_⟩
  have e := l O (every_pair_gives_the_second_line P.question P.everything) A
  simp only [map_sub, Finsupp.linearCombination_single, one_smul] at e
  have e' : rate O (whole Fin.val M') c'.val = rate O (whole Fin.val M) c.val := sub_eq_zero.1 e
  have := comes_rate (O := O) (whole Fin.val M') c'.val a'
  rwa [e', rate_is hr] at this

theorem where_it_is (M : Moments n) (h : M.amplitude ≠ 0) (i : ℕ) (c : Fin n) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, ThePage O → (∀ p ∈ L, O.Again p.2) →
      ∀ {m : ℕ} (q : Course m), Later ((Course.run M).ask i c) q → Proper q → O.Again q →
        O.Comes q i (‖M.amplitude c‖ ^ 2 / ∑ b, ‖M.amplitude b‖ ^ 2) := by
  obtain ⟨L, f, l⟩ := born_from_everything M h i c
  exact ⟨L, f, fun O P A => l O P.question P.everything A⟩

/-- **The stronger reading is needed.** There are a finite list of courses and a finite occupant that performs them,
in which every state occurs again and again, every answer with a nonzero amount occurs, and only what is drawn is
written. It does not satisfy `EveryPair`, and one of its relative frequencies is not the Born share. -/
theorem the_word_is_needed : ∃ (L : List (Σ n, Course n)) (O : Occupant), Fair L ∧ Drawn O ∧ (∀ p ∈ L, O.Again p.2) ∧
    (∀ x T, ∃ s, T ≤ s ∧ at_time O.step O.start s = x) ∧
    (∀ {n : ℕ} (p : Course n), O.Again p → ∀ Y, amount (draw (act p)) Y ≠ 0 → ∃ x, O.Does p x ∧ O.page x = Y) ∧
    ¬ EveryPair O ∧ O.Comes (whole Fin.val oneAndTwo) 0 (1 / 2) ∧ ‖oneAndTwo.amplitude 0‖ ^ 2 / ∑ b, ‖oneAndTwo.amplitude b‖ ^ 2 = 1 / 5 := by
  have live := one_third_and_one_fifth.1
  obtain ⟨L, f, l⟩ := the_square_is_one_of_them oneAndTwo live 0
  obtain ⟨O, d, every, answers, all, aw, half, fifth⟩ := every_answer_comes L f
  refine ⟨L, O, f, d, all, every, answers, fun P => ?_, half, fifth⟩
  have e := l O (every_pair_gives_the_second_line d P) all
  simp only [Finsupp.linearCombination_single, one_smul] at e
  have e' : rate O (whole Fin.val oneAndTwo) 0 = 1 / 5 := e.trans fifth
  rw [rate_is half] at e'
  norm_num at e'

end Paper50.InMarks
end

open Paper50.InMarks in
#print axioms every_answer_comes
open Paper50.InMarks in
#print axioms every_pair_gives_the_second_line
open Paper50.InMarks in
#print axioms born_from_everything
open Paper50.InMarks in
#print axioms one_how_often
open Paper50.InMarks in
#print axioms the_other_places
open Paper50.InMarks in
#print axioms where_it_is
open Paper50.InMarks in
#print axioms the_word_is_needed

/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import WhereItIsFound

/-!
# An occupant that performs a given list of courses

The theorems of this development concern occupants that perform a finite list of courses again and again. This file
constructs such occupants. An occupant can be built from any finite, nonempty family of pairs of a course and a page: it
passes through the family in a cycle (`goes_round_all`), and its relative frequencies are counts over the family
(`comes_round_all`).

To obtain the Born shares, each page is included in proportion to its amount, and each course in the same number. The
numbers of states that result are computed in `states_with`.

`NothingLeftOut` is an intermediate form of the property that the line of the foundation states. `Everything.lean` proves
that it implies the form with pairs.
-/

set_option autoImplicit false

section
open Matrix Complex Filter Topology

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several One ids asks)
open Classical

variable {n : ℕ}

/-! ## An occupant that passes through a family in a cycle -/

section around
variable {ι : Type} [Fintype ι] [Nonempty ι] (E : ι → (Σ n, Course n) × Finset ℕ)

/-- The occupant that passes through the members of a finite family in a cycle. -/
noncomputable def goes_round_all : Occupant where
  X := Fin (Fintype.card ι)
  finite := inferInstance
  step x := ⟨(x.val + 1) % Fintype.card ι, Nat.mod_lt _ Fintype.card_pos⟩
  start := ⟨0, Fintype.card_pos⟩
  does x := (E ((Fintype.equivFin ι).symm x)).1
  page x := (E ((Fintype.equivFin ι).symm x)).2

theorem at_time_round (s : ℕ) : at_time (goes_round_all E).step (goes_round_all E).start s =
    (⟨s % Fintype.card ι, Nat.mod_lt _ Fintype.card_pos⟩ : Fin (Fintype.card ι)) := by
  induction s with
  | zero => apply Fin.ext; show 0 = 0 % _; simp
  | succ s ih =>
    rw [at_time, Function.iterate_succ_apply', ← at_time, ih]
    apply Fin.ext
    show (s % _ + 1) % _ = (s + 1) % _
    rw [Nat.mod_add_mod]

theorem count_round (P : (goes_round_all E).X → Bool) (Q : ι → Prop) (h : ∀ i, P (Fintype.equivFin ι i) = true ↔ Q i) :
    moments (goes_round_all E).step (goes_round_all E).start P (Fintype.card ι) = (Finset.univ.filter Q).card := by
  rw [moments, Finset.card_filter, Finset.sum_range, Finset.card_filter, ← (Fintype.equivFin ι).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : at_time (goes_round_all E).step (goes_round_all E).start ((Fintype.equivFin ι i).val) = Fintype.equivFin ι i := by
    rw [at_time_round]; exact Fin.ext (Nat.mod_eq_of_lt (Fintype.equivFin ι i).isLt)
  rw [e]
  by_cases q : Q i
  · rw [if_pos q, if_pos ((h i).2 q)]
  · rw [if_neg q, if_neg fun z => q ((h i).1 z)]

/-- The member `i` of the family is the course `p`. -/
def Is (p : Course n) (i : ι) : Prop := ∃ q : Course n, (E i).1 = ⟨n, q⟩ ∧ SameDrawing (act q) (act p)

theorem does_round (p : Course n) (i : ι) : (goes_round_all E).Does p (Fintype.equivFin ι i) ↔ Is E p i := by
  show (∃ q : Course n, (E ((Fintype.equivFin ι).symm (Fintype.equivFin ι i))).1 = _ ∧ _) ↔ _
  rw [Equiv.symm_apply_apply]; rfl

theorem page_round (i : ι) : (goes_round_all E).page (Fintype.equivFin ι i) = (E i).2 := by
  show (E ((Fintype.equivFin ι).symm (Fintype.equivFin ι i))).2 = _; rw [Equiv.symm_apply_apply]

theorem again_round (p : Course n) : (goes_round_all E).Again p ↔ ∃ i, Is E p i := by
  constructor
  · intro a
    obtain ⟨s, -, h⟩ := a 0
    refine ⟨(Fintype.equivFin ι).symm (at_time (goes_round_all E).step (goes_round_all E).start s), ?_⟩
    rw [← does_round]; rwa [Equiv.apply_symm_apply]
  · rintro ⟨i, h⟩ T
    refine ⟨(Fintype.equivFin ι i).val + Fintype.card ι * T, ?_, ?_⟩
    · nlinarith [Fintype.card_pos (α := ι)]
    · rw [at_time_round]
      have : (⟨((Fintype.equivFin ι i).val + Fintype.card ι * T) % Fintype.card ι, Nat.mod_lt _ Fintype.card_pos⟩ : Fin (Fintype.card ι)) = Fintype.equivFin ι i :=
        Fin.ext (by simp [Nat.mod_eq_of_lt])
      rw [this]; exact (does_round E p i).2 h

/-- The relative frequencies of this occupant are counts over the family. -/
theorem comes_round_all (p : Course n) (i : ℕ) (a : (goes_round_all E).Again p) : (goes_round_all E).Comes p i
    (((Finset.univ.filter fun j => Is E p j ∧ i ∈ (E j).2).card : ℝ) / (Finset.univ.filter fun j => Is E p j).card) := by
  have L0 : 0 < Fintype.card ι := Fintype.card_pos
  have e : at_time (goes_round_all E).step (goes_round_all E).start (0 + Fintype.card ι) = at_time (goes_round_all E).step (goes_round_all E).start 0 := by
    rw [at_time_round, at_time_round]; exact Fin.ext (by simp)
  have t1 := steady _ _ (fun x => decide ((goes_round_all E).Does p x ∧ i ∈ (goes_round_all E).page x)) L0 e
  have t2 := steady _ _ (fun x => decide ((goes_round_all E).Does p x)) L0 e
  have z : ∀ P : (goes_round_all E).X → Bool, moments (goes_round_all E).step (goes_round_all E).start P 0 = 0 := fun P => by simp [moments]
  rw [z, Nat.sub_zero, zero_add, count_round E _ (fun j => Is E p j ∧ i ∈ (E j).2)
    (fun j => by rw [decide_eq_true_iff, does_round, page_round])] at t1
  rw [z, Nat.sub_zero, zero_add, count_round E _ (fun j => Is E p j) (fun j => by rw [decide_eq_true_iff, does_round])] at t2
  have c0 : ((Finset.univ.filter fun j => Is E p j).card : ℝ) ≠ 0 := by
    obtain ⟨j, hj⟩ := (again_round E p).1 a
    have : 0 < (Finset.univ.filter fun j => Is E p j).card := Finset.card_pos.2 ⟨j, by simp [hj]⟩
    exact_mod_cast this.ne'
  have L1 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast L0.ne'
  have t := t1.div t2 (div_ne_zero c0 L1)
  rw [div_div_div_cancel_right₀ L1] at t
  have lim : ∀ {a b : ℝ} {g : ℕ → ℝ}, Tendsto g atTop (𝓝 a) → a = b → Tendsto g atTop (𝓝 b) := fun h e => e ▸ h
  unfold Occupant.Comes
  refine Tendsto.congr' ?_ (lim t (by congr!))
  filter_upwards [eventually_gt_atTop 0] with T hT
  have T0 : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  convert div_div_div_cancel_right₀ T0 _ _
  rfl

end around

/-! ## Totals of equal drawings -/

theorem total_same {p q : Act n} (h : SameDrawing p q) : total p = total q := by
  rw [total, total, h.1]; exact Finset.sum_congr rfl fun Y _ => amount_calc h.2 Y

theorem a_way_there {r : Row n} {Y : Finset ℕ} (h : amount r Y ≠ 0) : ∃ w ∈ r, w.yes = Y := by
  by_contra no
  push Not at no
  apply h
  rw [amount, Finset.sum_eq_zero]
  intro c _
  have : tally r Y c = 0 := by
    rw [tally, List.sum_eq_zero]
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact if_neg fun q => no w hw q.1
  rw [this]; simp

/-! ## Amounts as natural numbers -/

/-- The amount as a natural number. -/
noncomputable def nat_amount (r : Row n) (Y : Finset ℕ) : ℕ := (amount_nat r Y).choose
theorem nat_amount_is (r : Row n) (Y : Finset ℕ) : (nat_amount r Y : ℝ) = amount r Y := (amount_nat r Y).choose_spec.symm

end Paper50.InMarks
end

section
open Matrix Complex Filter Topology

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several One ids asks)
open Classical

variable {n : ℕ}

/-- **The relative frequency of an answer is determined by what the occupant does.** It exists and is unique. -/
theorem fixed_by_what_it_does (O : Occupant) (p : Course n) (i : ℕ) (a : O.Again p) : ∃! r, O.Comes p i r := by
  obtain ⟨r, h⟩ := comes_some p i a
  exact ⟨r, h, fun s k => (rate_is k).symm.trans (rate_is h)⟩

/-- Only what is drawn is written on the page, for courses with a nonzero total. -/
def Drawn (O : Occupant) : Prop := ∀ {n : ℕ} (p : Course n) x, Proper p → Left p → O.Does p x → ∃ w ∈ draw (act p), w.yes = O.page x

/-! ## The amount of a run asked at each strip -/

theorem tally_whole (M : Moments n) (s : Fin n) : tally (draw (act (whole Fin.val M))) {s.val} s = M.amplitude s := by
  rw [whole, act_each, draw_asks]
  have : ((row M).map fun w => if w.strip ∈ List.finRange n then askAll Fin.val w else w) = (row M).map (askAll Fin.val) :=
    List.map_congr_left fun w _ => by simp
  show tally ((row M).map fun w => if w.strip ∈ List.finRange n then askAll Fin.val w else w) _ _ = _
  rw [this]
  have t : ∀ r : Row n, (∀ w ∈ r, w.yes = ∅) → tally (r.map (askAll Fin.val)) {s.val} s = tally r ∅ s := fun r => by
    induction r with
    | nil => intro _; simp [tally]
    | cons w r ih =>
      intro h
      have hw := h w List.mem_cons_self
      rw [List.map_cons, tally_cons, tally_cons, ih fun v hv => h v (List.mem_cons_of_mem _ hv)]
      congr 1
      by_cases x : w.strip = s
      · subst x; simp [askAll, hw]
      · simp [askAll, x]
  rw [t (row M) fun w hw => Finset.subset_empty.1 (yes_in (Act.run M) w hw), tally_row, if_pos rfl]

theorem amount_whole (M : Moments n) (s : Fin n) (h : M.amplitude s ≠ 0) : amount (draw (act (whole Fin.val M))) {s.val} ≠ 0 := by
  have p : 0 < ‖tally (draw (act (whole Fin.val M))) {s.val} s‖ ^ 2 := by rw [tally_whole]; have := norm_pos_iff.2 h; positivity
  exact (Finset.sum_pos' (f := fun c => ‖tally (draw (act (whole Fin.val M))) {s.val} c‖ ^ 2) (fun _ _ => sq_nonneg _) ⟨s, Finset.mem_univ _, p⟩).ne'

/-! ## An intermediate form of the property -/

/-- An intermediate form of the property. Every state occurs again and again. If two courses have a common beginning
and both are performed, then the states in which they are performed correspond one to one, and corresponding states
agree on the answers of the common beginning. -/
structure NothingLeftOut (O : Occupant) : Prop where
  every : ∀ x T, ∃ s, T ≤ s ∧ at_time O.step O.start s = x
  goes_with : ∀ {n m m' : ℕ} (b : Course n) (q : Course m) (q' : Course m'), Later b q → Later b q' → Proper q → Proper q' →
    Left b → O.Again q → O.Again q' → ∃ e : {x // O.Does q x} ≃ {x // O.Does q' x}, ∀ x, ∀ i ∈ ids (act b), i ∈ O.page (e x).1 ↔ i ∈ O.page x.1

section once
variable {X : Type} [Fintype X] (step : X → X) (start : X)

/-- If every state occurs again and again, then each state occurs exactly once in a period. -/
theorem once_in_a_round (every : ∀ x T, ∃ s, T ≤ s ∧ at_time step start s = x) :
    at_time step start (0 + Fintype.card X) = at_time step start 0 ∧
    ∀ P : X → Bool, moments step start P (Fintype.card X) = (Finset.univ.filter fun x => P x = true).card := by
  have next : ∀ s, at_time step start (s + 1) = step (at_time step start s) := fun s => Function.iterate_succ_apply' _ _ _
  have onto : Function.Surjective step := fun x => by
    obtain ⟨s, h, e⟩ := every x 1
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact ⟨_, (next r).symm.trans e⟩
  have inj : Function.Injective step := Finite.injective_iff_surjective.2 onto
  -- no state occurs twice in a period
  have apart : ∀ s t, s < t → t < Fintype.card X → at_time step start s ≠ at_time step start t := by
    intro s t st tN e
    have e' : at_time step start (s + (t - s)) = at_time step start s := by rw [Nat.add_sub_cancel' st.le]; exact e.symm
    have few : Function.Surjective fun j : Fin (t - s) => at_time step start (s + j.val) := by
      have back : ∀ k, ∃ j : Fin (t - s), at_time step start (s + j.val) = at_time step start (s + k) := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          by_cases h : k < t - s
          · exact ⟨⟨k, h⟩, rfl⟩
          · obtain ⟨j, hj⟩ := ih (k - (t - s)) (by omega)
            refine ⟨j, hj.trans ?_⟩
            have := goes_round step start s (t - s) e' (s + (k - (t - s))) (Nat.le_add_right _ _)
            rw [show s + (k - (t - s)) + (t - s) = s + k by omega] at this
            exact this.symm
      intro x
      obtain ⟨u, hu, e⟩ := every x s
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu
      obtain ⟨j, hj⟩ := back k
      exact ⟨j, hj.trans e⟩
    have := Fintype.card_le_of_surjective _ few
    rw [Fintype.card_fin] at this
    omega
  let f : Fin (Fintype.card X) → X := fun j => at_time step start j.val
  have fi : Function.Injective f := fun a b e => by
    rcases Nat.lt_trichotomy a.val b.val with h | h | h
    · exact absurd e (apart _ _ h b.isLt)
    · exact Fin.ext h
    · exact absurd e.symm (apart _ _ h a.isLt)
  have fb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨fi, by simp⟩
  have N0 : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨start⟩
  refine ⟨?_, fun P => ?_⟩
  · obtain ⟨j, hj⟩ := fb.2 (at_time step start (Fintype.card X))
    have j0 : j.val = 0 := by
      by_contra z
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero z
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero N0.ne'
      have : at_time step start r = at_time step start m := inj (by
        rw [← next, ← next, ← Nat.succ_eq_add_one, ← Nat.succ_eq_add_one, ← hr, ← hm]; exact hj)
      exact apart r m (by have := j.isLt; omega) (by omega) this
    rw [zero_add, ← hj]; show at_time step start j.val = _; rw [j0]
  · rw [moments, Finset.card_filter, Finset.sum_range, Finset.card_filter]
    exact (Equiv.ofBijective f fb).sum_comp fun x => if P x = true then 1 else 0
end once

end Paper50.InMarks
end

section
open Matrix Complex Filter Topology

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several One ids asks)
open Classical

variable {n : ℕ}

/-- The sum of the amounts of the pages with the property `Q`, divided by the total. -/
noncomputable def joint (p : Act n) (Q : Finset ℕ → Prop) : ℝ := (∑ Y ∈ (ids p).powerset, if Q Y then amount (draw p) Y else 0) / total p

/-- What is done and asked later does not change these sums for the pages of an earlier course. -/
theorem joint_later {m : ℕ} {b : Course n} {q : Course m} (h : Later b q) (R : Finset ℕ → Prop) :
    Proper q → ids (act b) ⊆ ids (act q) ∧ joint (act q) (fun Y => R (Y ∩ ids (act b))) = joint (act b) fun Y => R (Y ∩ ids (act b)) := by
  induction h with
  | now => exact fun _ => ⟨Finset.Subset.refl _, rfl⟩
  | @ways m q S _ ih =>
    intro p
    obtain ⟨s, e⟩ := ih p.1
    refine ⟨by rw [ids_ways _ p.2.1]; exact s, Eq.trans ?_ e⟩
    obtain ⟨N, pos, h⟩ := amount_several p.2.1 p.2.2
    have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
    show joint (several (act q) S) _ = _
    rw [joint, joint, total, total, OneDrawing.ids_several S p.2.1]
    simp only [h]
    rw [← Finset.mul_sum, ← mul_div_mul_left _ (∑ Y ∈ (ids (act q)).powerset, amount (draw (act q)) Y) N0]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun Y _ => by split_ifs <;> simp
  | @room m q r _ ih =>
    intro p
    obtain ⟨s, e⟩ := ih p
    refine ⟨s, Eq.trans ?_ e⟩
    show joint ((act q).room r) _ = _
    simp only [joint, total, ids, amount_room]
  | @ask m q k c _ ih =>
    intro p
    obtain ⟨s, e⟩ := ih p.1
    refine ⟨s.trans (Finset.subset_insert _ _), Eq.trans ?_ e⟩
    show joint ((act q).ask k c) _ = _
    rw [joint, joint, total_ask _ c p.2]
    congr 1
    simp only [ids]
    rw [Finset.sum_powerset_insert p.2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Y hY => ?_
    have : insert k Y ∩ ids (act b) = Y ∩ ids (act b) := Finset.insert_inter_of_notMem fun z => p.2 (s z)
    rw [this]
    by_cases z : R (Y ∩ ids (act b))
    · rw [if_pos z, if_pos z, if_pos z]; exact (amount_ask _ c p.2 (no_mem p.2 hY)).2
    · rw [if_neg z, if_neg z, if_neg z, add_zero]

theorem joint_same {p q : Act n} (h : SameDrawing p q) (Q : Finset ℕ → Prop) : joint p Q = joint q Q := by
  rw [joint, joint, total_same h, h.1]
  congr 1; exact Finset.sum_congr rfl fun Y _ => by rw [amount_calc h.2 Y]

/-! ## The states: each page in proportion to its amount, and each course equally often -/

/-- Two courses are one thing. -/
def Alike (w v : Σ n, Course n) : Prop := ∃ q : Course v.1, w = ⟨v.1, q⟩ ∧ SameDrawing (act q) (act v.2)

theorem Alike.refl (w : Σ n, Course n) : Alike w w := ⟨w.2, rfl, rfl, .refl _⟩
theorem Alike.symm {w v : Σ n, Course n} (h : Alike w v) : Alike v w := by
  obtain ⟨n, p⟩ := w; obtain ⟨m, u⟩ := v
  obtain ⟨q, e, k⟩ := h
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
  obtain rfl := eq_of_heq e
  exact ⟨u, rfl, k.symm⟩
theorem Alike.trans {w v u : Σ n, Course n} (h : Alike w v) (k : Alike v u) : Alike w u := by
  obtain ⟨n, p⟩ := w; obtain ⟨m, r⟩ := v; obtain ⟨l, s⟩ := u
  obtain ⟨q, e, a⟩ := h
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
  obtain rfl := eq_of_heq e
  obtain ⟨q', e', a'⟩ := k
  obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 e'
  obtain rfl := eq_of_heq e'
  exact ⟨p, rfl, a.trans a'⟩

/-- The total of a course as a natural number. -/
noncomputable def tot (w : Σ n, Course n) : ℕ := ∑ Y ∈ (ids (act w.2)).powerset, nat_amount (draw (act w.2)) Y
theorem tot_is (w : Σ n, Course n) : (tot w : ℝ) = total (act w.2) := by
  rw [tot, total, Nat.cast_sum]; exact Finset.sum_congr rfl fun Y _ => nat_amount_is _ _

/-- The number of members of the list that are the same thing as the given course. -/
noncomputable def kin (L : List (Σ n, Course n)) (w : Σ n, Course n) : ℕ := (Finset.univ.filter fun a : Fin L.length => Alike (L.get a) w).card

/-- A common multiple of the totals and of these numbers. -/
noncomputable def all_told (L : List (Σ n, Course n)) : ℕ := (∏ a, tot (L.get a)) * ∏ a, kin L (L.get a)

/-- The number of copies of each page per unit of its amount. -/
noncomputable def times_each (L : List (Σ n, Course n)) (a : Fin L.length) : ℕ := all_told L / (tot (L.get a) * kin L (L.get a))

/-- The states of the occupant. -/
abbrev States (L : List (Σ n, Course n)) : Type :=
  Σ a : Fin L.length, Σ Y : (ids (act (L.get a).2)).powerset, Fin (times_each L a * nat_amount (draw (act (L.get a).2)) Y)

/-- The course and the page of a state. -/
noncomputable def gives (L : List (Σ n, Course n)) (t : States L) : (Σ n, Course n) × Finset ℕ := (L.get t.1, t.2.1)

section
variable {L : List (Σ n, Course n)}

theorem kin_pos (a : Fin L.length) : 0 < kin L (L.get a) := Finset.card_pos.2 ⟨a, by simp [Alike.refl]⟩
theorem tot_pos (f : Fair L) (a : Fin L.length) : 0 < tot (L.get a) := by
  have : (tot (L.get a) : ℝ) ≠ 0 := by rw [tot_is]; exact (f _ (L.get_mem a)).2
  exact Nat.pos_of_ne_zero (by exact_mod_cast this)
theorem all_told_pos (f : Fair L) : 0 < all_told L :=
  Nat.mul_pos (Finset.prod_pos fun a _ => tot_pos f a) (Finset.prod_pos fun a _ => kin_pos a)
theorem times_each_is (f : Fair L) (a : Fin L.length) :
    (times_each L a : ℝ) = all_told L / (total (act (L.get a).2) * kin L (L.get a)) := by
  have dv : tot (L.get a) * kin L (L.get a) ∣ all_told L :=
    Nat.mul_dvd_mul (Finset.dvd_prod_of_mem (fun a => tot (L.get a)) (Finset.mem_univ a)) (Finset.dvd_prod_of_mem (fun a => kin L (L.get a)) (Finset.mem_univ a))
  have nz : ((tot (L.get a) * kin L (L.get a) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos (tot_pos f a) (kin_pos a)).ne'
  rw [times_each, Nat.cast_div dv nz, Nat.cast_mul, tot_is]

theorem kin_same {w v : Σ n, Course n} (h : Alike w v) : kin L w = kin L v := by
  unfold kin; congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun k => k.trans h, fun k => k.trans h.symm⟩

/-- The number of states in which `p` is performed and the page has the property `Q`. -/
theorem states_with (f : Fair L) (p : Course n) (Q : Finset ℕ → Prop) (some : ∃ a : Fin L.length, Alike (L.get a) ⟨n, p⟩) :
    ((Finset.univ.filter fun t : States L => Is (gives L) p t ∧ Q (gives L t).2).card : ℝ) = all_told L * joint (act p) Q := by
  have K0 : (kin L ⟨n, p⟩ : ℝ) ≠ 0 := by
    obtain ⟨a, ha⟩ := some
    have : 0 < kin L ⟨n, p⟩ := Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
    exact_mod_cast this.ne'
  rw [Finset.card_filter, Fintype.sum_sigma, Nat.cast_sum]
  have each : ∀ a : Fin L.length, ((∑ s : (Σ Y : (ids (act (L.get a).2)).powerset, Fin (times_each L a * nat_amount (draw (act (L.get a).2)) Y)),
      if Is (gives L) p ⟨a, s⟩ ∧ Q (gives L ⟨a, s⟩).2 then 1 else 0 : ℕ) : ℝ)
      = if Alike (L.get a) ⟨n, p⟩ then all_told L * joint (act p) Q / kin L ⟨n, p⟩ else 0 := by
    intro a
    rw [Fintype.sum_sigma, Nat.cast_sum]
    by_cases k : Alike (L.get a) ⟨n, p⟩
    · have k' : ∀ s, Is (gives L) p ⟨a, s⟩ := fun s => k
      have one : ∀ Y : (ids (act (L.get a).2)).powerset, ((∑ j : Fin (times_each L a * nat_amount (draw (act (L.get a).2)) Y),
          if Is (gives L) p ⟨a, Y, j⟩ ∧ Q (gives L ⟨a, Y, j⟩).2 then 1 else 0 : ℕ) : ℝ)
          = times_each L a * if Q Y.1 then amount (draw (act (L.get a).2)) Y else 0 := fun Y => by
        by_cases z : Q Y.1
        · rw [if_pos z, ← nat_amount_is]; simp [k', gives, z]
        · rw [if_neg z]; simp [gives, z]
      rw [if_pos k, Finset.sum_congr rfl fun Y _ => one Y, ← Finset.mul_sum,
        Finset.sum_coe_sort (ids (act (L.get a).2)).powerset fun Y => if Q Y then amount (draw (act (L.get a).2)) Y else 0]
      have T0 : total (act (L.get a).2) ≠ 0 := (f _ (L.get_mem a)).2
      have j : joint (act (L.get a).2) Q = joint (act p) Q := by
        obtain ⟨q, e, s⟩ := k
        have put : ∀ w : Σ n, Course n, w = ⟨n, q⟩ → joint (act w.2) Q = joint (act q) Q := by rintro _ rfl; rfl
        exact (put _ e).trans (joint_same s Q)
      rw [times_each_is f, kin_same k, ← j, joint]
      field_simp
    · have k' : ∀ s, ¬ Is (gives L) p ⟨a, s⟩ := fun s => k
      rw [if_neg k]; simp [k']
  rw [Finset.sum_congr rfl fun a _ => each a, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  show (kin L ⟨n, p⟩ : ℝ) * _ = _
  field_simp
end

end Paper50.InMarks
end

open Paper50.InMarks in
#print axioms fixed_by_what_it_does

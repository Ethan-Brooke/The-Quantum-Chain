/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import Everything

/-!
# The foundation as it is written

`AsWritten` contains no condition on the total of a course. This file shows that none is needed.

* `as_written_gives_the_page`: everything that was proved with the condition follows without it.
* `whatever_is_asked_later_always`: the relative frequency of an answer does not depend on what is asked later.
* `one_would_be_one_and_a_half`: there are four courses in which everything cancels that no occupant of the foundation
  performs all four of, again and again. The theorems of this development therefore concern lists of courses with a
  nonzero total.
* `there_can_be_one_always`: for every finite list of proper courses with a nonzero total there is an occupant of the
  foundation that performs them all. Hence the theorems are not vacuous.
-/

set_option autoImplicit false

section
open Matrix Complex Filter Topology

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several One ids asks asks_perm question_and_several several_run)
open Classical

variable {n : ℕ}

theorem as_written_gives_the_page {O : Occupant} (W : AsWritten O) : ThePage O :=
  ⟨fun p x h _ d => W.question p x h d, ⟨W.every, fun b _ => W.pairs b⟩⟩

/-- **The relative frequency of an answer does not depend on what is asked later.** This holds for every course. -/
theorem whatever_is_asked_later_always {O : Occupant} (W : AsWritten O) {m m' : ℕ} (b : Course n) (q : Course m) (q' : Course m')
    (h : Later b q) (h' : Later b q') (p : Proper q) (p' : Proper q') (a : O.Again q) (a' : O.Again q') :
    ∀ i ∈ ids (act b), ∀ r, O.Comes q i r → O.Comes q' i r := by
  intro i hi r c
  have := O.finite
  have := Fintype.ofFinite O.X
  obtain ⟨R, N, fR, fN, e, told, tells, does⟩ := W.pairs b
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
  have c' := often_is_states W.every q i a
  rw [tendsto_nhds_unique c c', alone q h p a, ← alone q' h' p' a']
  exact often_is_states W.every q' i a'

section
variable {O : Occupant}

/-- If a run is asked at every strip, the system is found at exactly one, and at one that carries a way. -/
theorem found_where_it_has_been (W : AsWritten O) (M : Moments n) {x : O.X} (d : O.Does (whole Fin.val M) x) :
    ∃ s : Fin n, O.page x = {s.val} ∧ M s ≠ [] := by
  obtain ⟨w, hw, e⟩ := W.question _ x (whole_proper Fin.val_injective M) d
  rw [whole, act_each, draw_asks] at hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
  have y : v.yes = ∅ := Finset.subset_empty.1 (yes_in (Act.run M) v hv)
  refine ⟨v.strip, by rw [← e]; simp [askAll, y], fun z => ?_⟩
  change v ∈ row M at hv
  simp only [row, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hv
  obtain ⟨c, s, hs, rfl⟩ := hv
  rw [z] at hs; exact absurd hs (by simp)

theorem nowhere_else (W : AsWritten O) (M : Moments n) (c : Fin n) (z : M c = []) :
    rate O (whole Fin.val M) c.val = 0 := by
  apply rate_is
  have : (fun x => decide (O.Does (whole Fin.val M) x ∧ c.val ∈ O.page x)) = fun _ => false := funext fun x => by
    rw [decide_eq_false_iff_not]
    rintro ⟨d, h⟩
    obtain ⟨s, e, ne⟩ := found_where_it_has_been W M d
    rw [e, Finset.mem_singleton] at h
    exact ne ((Fin.ext h : c = s) ▸ z)
  unfold Occupant.Comes
  rw [this]
  simp [moments]

theorem they_make_one_always (W : AsWritten O) (M : Moments n) (a : O.Again (whole Fin.val M)) :
    ∑ c : Fin n, rate O (whole Fin.val M) c.val = 1 := by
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
        obtain ⟨s, e, -⟩ := found_where_it_has_been W M d
        exact ⟨s, hu, d, by rw [e]; simp⟩
      · rintro ⟨c, hu, d, -⟩; exact ⟨hu, d⟩
    · intro c _ d _ cd
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu hv
      simp only [Finset.mem_filter, decide_eq_true_eq] at hu hv
      obtain ⟨s, e, -⟩ := found_where_it_has_been W M hu.2.1
      rw [e, Finset.mem_singleton] at hu hv
      exact cd (Fin.ext (hu.2.2.trans hv.2.2.symm))
  exact (tendsto_nhds_unique (tendsto_const_nhds.congr' one) t).symm

/-- An operation that is lossless and transfers nothing to a strip does not change how often the system is found
there. -/
theorem done_elsewhere_always (W : AsWritten O) (T : CoherentSum n) (ne : T ≠ []) (free : T.NoLoss) (c : Fin n) (lv : T.Leaves c) (M : Moments n)
    (a : O.Again (whole Fin.val M)) (a' : O.Again (whole Fin.val (T.onMoments M))) :
    rate O (whole Fin.val (T.onMoments M)) c.val = rate O (whole Fin.val M) c.val := by
  have iv : ∀ n, Function.Injective (Fin.val : Fin n → ℕ) := fun _ => Fin.val_injective
  have pb : Proper ((Course.run M).ask c.val c) := ⟨trivial, run_new M _⟩
  have ib : c.val ∈ ids (act ((Course.run M).ask c.val c)) := Finset.mem_insert_self _ _
  have pq : Proper (askEach Fin.val ((Course.run M).ask c.val c) ((List.finRange n).erase c)) :=
    proper_each (iv _) _ _ (rest_nodup c) (OneDrawing.rest_is_new (iv _) M c) pb
  have pt : Proper (((Course.run M).ask c.val c).ways T) := ⟨pb, ne, free⟩
  have pq' : Proper (askEach Fin.val (((Course.run M).ask c.val c).ways T) ((List.finRange n).erase c)) :=
    proper_each (iv _) _ _ (rest_nodup c) (by rw [ids_ways _ ne]; exact OneDrawing.rest_is_new (iv _) M c) pt
  have e2 : SameDrawing (act (((Course.run M).ask c.val c).ways T)) (act ((Course.run (T.onMoments M)).ask c.val c)) :=
    every_rule_is_calculated (((question_and_several (.run M) T ne c.val c lv).symm).trans ((several_run T ne M).ask c.val c))
  have s1 := first_then_rest (iv _) M c
  have s2 := (first_then_rest (iv _) (T.onMoments M) c).trans (each_same Fin.val ((List.finRange n).erase c) e2).symm
  rw [rate_same s1, rate_same s2]
  have b1 := (again_same s1).1 a
  have b2 := (again_same s2).1 a'
  exact rate_is (whatever_is_asked_later_always W _ _ _ (later_each _ _ .now) (later_each _ _ (.ways T .now)) pq pq' b1 b2 _ ib _ (comes_rate _ _ b1))
end

/-! ## Four courses in which everything cancels -/

/-- The four settings, once each. -/
def round4 : List State := [(true, true), (false, true), (false, false), (true, false)]

/-- A full round at each of three strips. -/
def full : Moments 3 := fun _ => round4

/-- The same with the strip `d` empty. -/
def but (d : Fin 3) : Moments 3 := fun c => if c = d then [] else round4

/-- A half-silvered mirror between `d` and `e`. -/
def mirror (d e : Fin 3) : CoherentSum 3 := [[], [.swap d e, .step 0, .step 1, .step 2]]

theorem mirror_free (d e : Fin 3) : (mirror d e).NoLoss := by
  refine ⟨2, by norm_num, ?_⟩
  let P : Matrix (Fin 3) (Fin 3) ℂ := Move.matrix (.swap d e)
  have m : (mirror d e).matrix = 1 + I • P := by
    have : Paper50.matrix [.swap d e, .step 0, .step 1, .step (2 : Fin 3)] = I • P := by
      ext r s
      fin_cases r <;> simp [Paper50.matrix, P, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal, Move.matrix]
    rw [CoherentSum.matrix, mirror]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, this]
    rfl
  have sy : Pᴴ = P := by
    ext r s
    have : r = Equiv.swap d e s ↔ s = Equiv.swap d e r := by
      constructor <;> rintro rfl <;> simp
    simp only [P, Move.matrix, Matrix.conjTranspose_apply, Matrix.of_apply, this]
    split_ifs <;> simp
  have sq : P * P = 1 := by
    ext r s
    rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap d e r)]
    · simp [P, Move.matrix, Matrix.one_apply, eq_comm]
    · intro k _ hk; simp [P, Move.matrix, hk]
    · simp
  rw [m, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, sy, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
    smul_mul_smul_comm, sq]
  have : star I * I = 1 := by simp
  rw [this]
  have : star I = -I := by simp
  rw [this]
  module

theorem mirror_leaves (d e c : Fin 3) (h : c ≠ d) (h' : c ≠ e) : (mirror d e).Leaves c := by
  intro u hu a ha
  simp only [mirror, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · simp [Paper50.matrix, Ne.symm ha]
  · revert h h' ha
    fin_cases d <;> fin_cases e <;> fin_cases c <;> fin_cases a <;>
      simp [Paper50.matrix, Move.matrix, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal, Equiv.swap_apply_def]

/-- A full round beside a way that is present can be removed. -/
theorem absorb {r : Row n} {w : Way n} (h : w ∈ r) : Calc (r ++ round4.map fun s => ⟨w.yes, w.strip, s⟩) r := by
  have p := List.perm_cons_erase h
  have q : (r ++ round4.map fun s => (⟨w.yes, w.strip, s⟩ : Way n)).Perm (([w] ++ round4.map fun s => (⟨w.yes, w.strip, s⟩ : Way n)) ++ r.erase w) := by
    refine (p.append_right _).trans ?_
    rw [List.cons_append, List.append_assoc, List.singleton_append]
    exact List.Perm.cons _ List.perm_append_comm
  refine (Calc.of_perm q).trans (.trans (.side (whole_round w.yes w.strip w.set) (.refl _)) (Calc.of_perm p.symm))

/-- A mirror between the empty strip `d` and the strip `e` produces the full round at each of the three strips. -/
theorem it_becomes_full (d e : Fin 3) (h : d ≠ e) : SameDrawing (act (.run ((mirror d e).onMoments (but d)))) (act (.run full)) := by
  refine ⟨rfl, ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin 3, (row ((mirror d e).onMoments (but d))).Perm (row full ++ round4.map fun s => ⟨∅, c, s⟩) := by
    revert h
    fin_cases d <;> fin_cases e <;> first
      | (intro h; exact absurd rfl h)
      | (intro _; first
          | exact ⟨0, by decide⟩
          | exact ⟨1, by decide⟩
          | exact ⟨2, by decide⟩)
  refine (Calc.of_perm hc).trans (absorb (w := ⟨∅, c, (true, true)⟩) ?_)
  fin_cases c <;> decide

/-- **Courses in which everything cancels.** Take three strips with a full round at each, and the same with one of the
three empty. No occupant of the foundation performs all four of these runs again and again, each asked at every strip.
The relative frequencies would have to add up both to one and to one and a half. -/
theorem one_would_be_one_and_a_half (O : Occupant) (W : AsWritten O) :
    ¬ (O.Again (whole Fin.val full) ∧ ∀ d, O.Again (whole Fin.val (but d))) := by
  rintro ⟨a, b⟩
  have view : ∀ c d e : Fin 3, d ≠ e → c ≠ d → c ≠ e → rate O (whole Fin.val full) c.val = rate O (whole Fin.val (but d)) c.val := by
    intro c d e de cd ce
    have s := each_same Fin.val (List.finRange 3) (p := .run ((mirror d e).onMoments (but d))) (q := .run full) (it_becomes_full d e de)
    have := done_elsewhere_always W (mirror d e) (by simp [mirror]) (mirror_free d e) c (mirror_leaves d e c cd ce) (but d) (b d) ((again_same s).2 a)
    exact (rate_same s _).symm.trans this
  have none : ∀ d : Fin 3, rate O (whole Fin.val (but d)) d.val = 0 := fun d => nowhere_else W _ d (by simp [but])
  have one := they_make_one_always W full a
  have ones := fun d => they_make_one_always W (but d) (b d)
  have o0 := ones 0; have o1 := ones 1; have o2 := ones 2
  have n0 := none 0; have n1 := none 1; have n2 := none 2
  rw [Fin.sum_univ_three] at one o0 o1 o2
  rw [n0, ← view 1 0 2 (by decide) (by decide) (by decide), ← view 2 0 1 (by decide) (by decide) (by decide)] at o0
  rw [n1, ← view 0 1 2 (by decide) (by decide) (by decide), ← view 2 1 0 (by decide) (by decide) (by decide)] at o1
  rw [n2, ← view 0 2 1 (by decide) (by decide) (by decide), ← view 1 2 0 (by decide) (by decide) (by decide)] at o2
  linarith

end Paper50.InMarks
end

section
open Matrix Complex Filter Topology

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several One ids asks)
open Classical

variable {n : ℕ}

/-- The occupant that is constructed in `AnOccupantForEveryList.lean` has only pages with a nonzero amount. -/
theorem what_is_on_its_page_is_left (L : List (Σ n, Course n)) (f : Fair L) (ne : L ≠ []) :
    ∃ O : Occupant, (∀ {n : ℕ} (p : Course n) x, O.Does p x → amount (draw (act p)) (O.page x) ≠ 0) ∧ NothingLeftOut O ∧ ∀ p ∈ L, O.Again p.2 := by
  have some : ∀ a : Fin L.length, ∃ Y : (ids (act (L.get a).2)).powerset, 0 < times_each L a * nat_amount (draw (act (L.get a).2)) Y := by
    intro a
    have pos : 0 < times_each L a := by
      have : (times_each L a : ℝ) ≠ 0 := by
        rw [times_each_is f]
        have h1 : (all_told L : ℝ) ≠ 0 := by exact_mod_cast (all_told_pos f).ne'
        have h2 : (kin L (L.get a) : ℝ) ≠ 0 := by exact_mod_cast (kin_pos a).ne'
        exact div_ne_zero h1 (mul_ne_zero (f _ (L.get_mem a)).2 h2)
      exact Nat.pos_of_ne_zero (by exact_mod_cast this)
    by_contra no
    push Not at no
    refine (tot_pos f a).ne' (Finset.sum_eq_zero fun Y hY => ?_)
    have := no ⟨Y, hY⟩
    exact (Nat.mul_eq_zero.1 (Nat.le_zero.1 this)).resolve_left pos.ne'
  have : Nonempty (States L) := by
    obtain ⟨Y, hY⟩ := some ⟨0, List.length_pos_of_ne_nil ne⟩
    exact ⟨⟨_, Y, ⟨0, hY⟩⟩⟩
  let O := goes_round_all (gives L)
  have : Finite O.X := O.finite
  have fin : Fintype O.X := Fintype.ofFinite O.X
  have again : ∀ a : Fin L.length, O.Again (L.get a).2 := fun a => by
    obtain ⟨Y, hY⟩ := some a
    exact (again_round _ _).2 ⟨⟨a, Y, ⟨0, hY⟩⟩, (L.get a).2, rfl, rfl, .refl _⟩
  refine ⟨O, ?_, ⟨?_, ?_⟩, fun p hp => by obtain ⟨a, rfl⟩ := List.get_of_mem hp; exact again a⟩
  · intro n p x d
    obtain ⟨t, rfl⟩ := (Fintype.equivFin (States L)).surjective x
    rw [does_round] at d
    obtain ⟨q, e, k⟩ := d
    rw [page_round]
    have a0 : amount (draw (act (L.get t.1).2)) t.2.1 ≠ 0 := by
      rw [← nat_amount_is]
      have := Nat.pos_of_mul_pos_left (t.2.2.pos)
      exact_mod_cast this.ne'
    rw [← amount_calc k.2]
    have put : ∀ (w : Σ n, Course n) (Y : Finset ℕ), w = ⟨n, q⟩ → amount (draw (act w.2)) Y ≠ 0 → amount (draw (act q)) Y ≠ 0 := by
      rintro _ Y rfl h; exact h
    exact put _ _ e a0
  · intro (x : Fin (Fintype.card (States L))) T
    refine ⟨x.val + Fintype.card (States L) * T, ?_, ?_⟩
    · nlinarith [Fintype.card_pos (α := States L)]
    · rw [at_time_round]
      exact Fin.ext (by
        show (x.val + Fintype.card (States L) * T) % Fintype.card (States L) = x.val
        rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt x.isLt)
  · intro n m m' b q q' h h' p p' _ a a'
    have two : ∀ {k : ℕ} (u : Course k), Later b u → Proper u → O.Again u → ∀ Z : Finset ℕ,
        (Fintype.card {x : {x // O.Does u x} // O.page x.1 ∩ ids (act b) = Z} : ℝ) = all_told L * joint (act b) fun Y => Y ∩ ids (act b) = Z := by
      intro k u hu pu au Z
      have s := (again_round _ _).1 au
      have w := states_with f u (fun Y => Y ∩ ids (act b) = Z) (by obtain ⟨j, hj⟩ := s; exact ⟨j.1, hj⟩)
      rw [(joint_later hu (fun Y => Y = Z) pu).2] at w
      rw [← w]
      congr 1
      rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => O.Does u x) (fun x => O.page x ∩ ids (act b) = Z)), ← Fintype.card_subtype]
      refine Fintype.card_congr ((Fintype.equivFin (States L)).subtypeEquiv fun j => ?_).symm
      show _ ↔ (goes_round_all (gives L)).Does u _ ∧ (goes_round_all (gives L)).page _ ∩ _ = Z
      rw [does_round, page_round]
    have eq : ∀ Z : Finset ℕ, Fintype.card {x : {x // O.Does q x} // O.page x.1 ∩ ids (act b) = Z}
        = Fintype.card {x : {x // O.Does q' x} // O.page x.1 ∩ ids (act b) = Z} := fun Z => by
      exact_mod_cast (two q h p a Z).trans (two q' h' p' a' Z).symm
    let F : {x // O.Does q x} → Finset ℕ := fun x => O.page x.1 ∩ ids (act b)
    let F' : {x // O.Does q' x} → Finset ℕ := fun x => O.page x.1 ∩ ids (act b)
    let e : {x // O.Does q x} ≃ {x // O.Does q' x} :=
      (Equiv.sigmaFiberEquiv F).symm.trans ((Equiv.sigmaCongrRight fun Z => Fintype.equivOfCardEq (eq Z)).trans (Equiv.sigmaFiberEquiv F'))
    have keeps : ∀ x, F' (e x) = F x := fun x => ((Fintype.equivOfCardEq (eq (F x))) ⟨x, rfl⟩).2
    refine ⟨e, fun x i hi => ?_⟩
    have := congrArg (fun Z => i ∈ Z) (keeps x)
    simp only [F, F', Finset.mem_inter, hi, and_true, eq_iff_iff] at this
    exact this

/-- Operations and questions preserve the property that the total is not zero. -/
theorem left_later {m : ℕ} {b : Course n} {q : Course m} (h : Later b q) : Proper q → (Left q ↔ Left b) := by
  induction h with
  | now => exact fun _ => Iff.rfl
  | ways S _ ih => exact fun p => (left_ways p).trans (ih p.1)
  | room r _ ih => exact fun p => left_room.trans (ih p)
  | ask k c _ ih => exact fun p => (left_ask p).trans (ih p.1)

/-- If one page has a nonzero amount, the total is not zero. -/
theorem something_is_left {p : Act n} {Y : Finset ℕ} (h : amount (draw p) Y ≠ 0) : total p ≠ 0 := by
  obtain ⟨w, hw, rfl⟩ := a_way_there h
  have : amount (draw p) w.yes ≤ total p :=
    Finset.single_le_sum (f := fun Y => amount (draw p) Y) (fun Y _ => amount_nonneg _ Y) (Finset.mem_powerset.2 (yes_in p w hw))
  exact (lt_of_lt_of_le (lt_of_le_of_ne (amount_nonneg _ _) (Ne.symm h)) this).ne'

/-- **There is such an occupant.** For every finite list of proper courses with a nonzero total there is an occupant
of the foundation that performs them all again and again. Every course that it performs has a nonzero total. -/
theorem there_can_be_one_always (L : List (Σ n, Course n)) (f : Fair L) (ne : L ≠ []) :
    ∃ O : Occupant, AsWritten O ∧ (∀ p ∈ L, O.Again p.2) ∧ ∀ {n : ℕ} (p : Course n) x, O.Does p x → Left p := by
  obtain ⟨O, d, P, a⟩ := what_is_on_its_page_is_left L f ne
  have left : ∀ {n : ℕ} (p : Course n) x, O.Does p x → Left p := fun p x h => something_is_left (d p x h)
  refine ⟨O, ⟨fun p x _ h => a_way_there (d p x h), P.every, fun {n} b => ?_⟩, a, left⟩
  by_cases l : Left b
  · exact (every_pair_of_nothing_left_out P).pairs b l
  have no : ∀ x, ¬ Begins O b x := fun x ⟨m, q, h, p, _, dx⟩ => l ((left_later h p).1 (left q x dx))
  exact ⟨PEmpty, PUnit, inferInstance, inferInstance,
    { toFun := fun x => absurd x.2 (no _), invFun := fun y => y.1.elim, left_inv := fun x => absurd x.2 (no _), right_inv := fun y => y.1.elim },
    fun r => r.elim, fun x => absurd x.2 (no _), fun q _ _ => ⟨fun _ => True, fun x => absurd x.2 (no _)⟩⟩

end Paper50.InMarks
end

open Paper50.InMarks in
#print axioms as_written_gives_the_page
open Paper50.InMarks in
#print axioms whatever_is_asked_later_always
open Paper50.InMarks in
#print axioms one_would_be_one_and_a_half
open Paper50.InMarks in
#print axioms there_can_be_one_always
open Paper50.InMarks in
#print axioms something_is_left

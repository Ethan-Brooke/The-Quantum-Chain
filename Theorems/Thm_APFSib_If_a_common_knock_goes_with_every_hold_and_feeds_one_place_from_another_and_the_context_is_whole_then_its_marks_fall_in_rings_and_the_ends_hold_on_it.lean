/-
name: APFSib_If_a_common_knock_goes_with_every_hold_and_feeds_one_place_from_another_and_the_context_is_whole_then_its_marks_fall_in_rings_and_the_ends_hold_on_it
title: If a common knock goes with every hold and feeds one place from another and the context is whole then its marks fall in rings and the ends hold on it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 A context here is states, a finite list of marks that is read, and steps. Nothing is said of rings, of pairs or of a quarter turn. Whole is: what every hold leaves as it is between two marks is only a number, any reading can be taken to any other, and what brings the list back brings everything back.
 Proved here: one_output_before', alikeM_one, every_hold_rearranges_the_list, what_turns_is_a_hold, paired_alike, a_table_goes_with_what_goes_in_places, the_marks_fall_in_rings, paired_hold, phases_from_marks, one_piece_between_rings, the_knock_on_numbers, the_general_result, a_vector_is_told, a_table_is_told, what_a_table_does_in_places, as_marks_hold, every_run_reaches, every_run_is_enough, the_drawn_form_is_whole, a_bare_mark_is_whole_and_no_ring.
note: Research, carried under record 196. It stands under no end by itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AContextGivenByAListOfMarksAndACommonKnockThatGoesWithEveryHoldAndWhenItIsWhole
import Theorems.Thm_APFSib_A_hold_leaves_no_record_anywhere_exactly_when_holds_can_put_the_whole_state_back_and_in_what_the_context_lists_every_hold_can_be_undone
import Theorems.Thm_APFSib_A_list_of_outputs_with_a_common_knock_is_held_rings_exactly_when_it_is_one_piece_and_there_is_one_way_round_its_outputs_that_no_hold_changes
import Definitions.Def_APFSib_WhatStaysThroughEveryHoldAndAContextWhoseListLeavesNothingOut
import Definitions.Def_APFSib_AWayRoundTheOutputsOfAListThatNoHoldChangesAndAListThatIsOnePiece

set_option autoImplicit false

namespace APFSib.FromMarks

open APFSib.RingsFromTheKnock APFSib.EveryContext APFSib.NoRecord APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFOccupant.RingWords APFOccupant.RingWordsSpread Matrix

open APFSib.K1Experiments APFSib.K2Readout

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

variable {S : Type} [Fintype S] [DecidableEq S]

/-- **1. Each output after goes by one output before.** Let a step keep nets. Then each output after it reads what one output before
read, turned over or not. No way back is asked, and no common knock. -/
theorem one_output_before' (f : (S → Bool) → (S → Bool)) (h : KeepsNets' f) (q : S) :
    ∃ (p : S) (s : Bool), ∀ x, f x q = xor (x p) s := by
  classical
  let g : (S → Bool) → ℤ := fun x => sgn (f x q)
  let off : (S → Bool) → Finset S := fun x => Finset.univ.filter fun p => x p = false
  -- any reading is had from the full one, a mark taken off at a time
  have key : ∀ x, g x = g allOn' + ∑ p ∈ off x, (g (offAt' p) - g allOn') := by
    intro x
    have e := h ([x] ++ List.replicate (off x).card allOn') ([allOn'] ++ (off x).toList.map offAt') (fun i => by
      have r : ((off x).toList.map fun p => sgn (offAt' p i)).sum = (off x).card - 2 * (if i ∈ off x then 1 else 0) := by
        rw [Finset.sum_map_toList]
        have t : ∀ p, sgn (offAt' p i) = 1 - 2 * (if i = p then 1 else 0) := fun p => by
          by_cases c : i = p <;> simp [offAt', sgn, c]
        simp only [t, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp only [net', List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_replicate,
        List.sum_replicate, List.map_map, Function.comp_def, r]
      cases c : x i
      · simp [off, c, sgn, allOn']; ring
      · simp [off, c, sgn, allOn']) q
    simp only [net', List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_replicate,
      List.sum_replicate, List.map_map, Function.comp_def, Finset.sum_map_toList] at e
    have e' : g x + (off x).card * g allOn' = g allOn' + ∑ p ∈ off x, g (offAt' p) := by simpa [g] using e
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  -- a reading and its reverse leave nothing
  have rev : g (fun _ => false) = - g allOn' := by
    have e := h [allOn', fun _ => false] [] (fun i => by simp [net', allOn', sgn]) q
    simp only [net', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
    have : g allOn' + g (fun _ => false) = 0 := by simpa [g] using e
    linarith
  let A : Finset S := Finset.univ.filter fun p => g (offAt' p) ≠ g allOn'
  have two : ∀ p, g (offAt' p) - g allOn' = if p ∈ A then -2 * g allOn' else 0 := by
    intro p
    by_cases c : g (offAt' p) = g allOn'
    · simp [A, c]
    · have a1 := sgn_cases (f (offAt' p) q)
      have a2 := sgn_cases (f allOn' q)
      have m : p ∈ A := by simp [A, c]
      rw [if_pos m]
      change g (offAt' p) = 1 ∨ g (offAt' p) = -1 at a1
      change g allOn' = 1 ∨ g allOn' = -1 at a2
      rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> simp [a1, a2] at c ⊢
  have key' : ∀ x, g x = g allOn' * (1 - 2 * ((off x ∩ A).card : ℤ)) := by
    intro x
    rw [key x, Finset.sum_congr rfl fun p _ => two p, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    ring
  have one : A.card = 1 := by
    have k := key' fun _ => false
    have o : off (fun _ => false) ∩ A = A := by ext p; simp [off]
    rw [rev, o] at k
    have a2 := sgn_cases (f allOn' q)
    change g allOn' = 1 ∨ g allOn' = -1 at a2
    rcases a2 with a2 | a2 <;> rw [a2] at k <;> omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp one
  refine ⟨p, !(f allOn' q), fun x => sgn_inj ?_⟩
  change g x = _
  rw [key' x, hp]
  have a2 : g allOn' = sgn (f allOn' q) := rfl
  cases c : x p
  · have m : off x ∩ {p} = {p} := by ext r; simp only [off, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; constructor; exact fun t => t.2; rintro rfl; exact ⟨c, rfl⟩
    rw [m, a2]; cases f allOn' q <;> simp [sgn]
  · have m : off x ∩ {p} = ∅ := by
      ext r
      simp only [off, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨t, rfl⟩
      rw [c] at t; exact absurd t (by decide)
    rw [m, a2]; cases f allOn' q <;> simp [sgn]

variable (C : Marks S)

omit [Fintype S] [DecidableEq S] in
theorem alikeM_one (x y : C.X) : AlikeM C [x] [y] ↔ C.reads x = C.reads y :=
  ⟨fun h => funext fun i => sgn_inj (by simpa [net'] using h i), fun h i => by simp [h]⟩

/-- **1. Every hold rearranges the list, each mark turned over or not.** -/
theorem every_hold_rearranges_the_list {f : C.X → C.X} (hf : HoldM C f) : ∃ (ρ : Equiv.Perm S) (t : S → Bool), ∀ x, C.reads (f x) = turn ρ t (C.reads x) := by
  choose s hs using C.every
  let g : (S → Bool) → S → Bool := fun o => C.reads (f (s o))
  have gr : ∀ x, g (C.reads x) = C.reads (f x) := fun x => (alikeM_one C _ _).1 ((hf [s (C.reads x)] [x]).1 ((alikeM_one C _ _).2 (hs _)))
  have keep : KeepsNets' g := fun P P' e => by
    have := (hf (P.map s) (P'.map s)).1 fun i => by simpa [List.map_map, Function.comp_def, hs] using e i
    intro i; simpa [List.map_map, Function.comp_def, g] using this i
  have inj : Function.Injective g := fun o o' e => by
    have := (hf [s o] [s o']).2 ((alikeM_one C _ _).2 e)
    simpa [hs] using (alikeM_one C _ _).1 this
  choose p t hp using fun i : S => one_output_before' g keep i
  have sur : Function.Surjective p := by
    by_contra ns
    obtain ⟨r, hr⟩ : ∃ r, ∀ i, p i ≠ r := by simpa [Function.Surjective] using ns
    have : g (fun _ => true) = g (fun q => decide (q ≠ r)) := by funext i; rw [hp, hp]; simp [hr i]
    have := congrFun (inj this) r; simp at this
  exact ⟨Equiv.ofBijective p ⟨Finite.injective_iff_surjective.2 sur, sur⟩, t, fun x => by rw [← gr]; funext i; rw [hp]; rfl⟩

omit [Fintype S] [DecidableEq S] in
/-- and whatever rearranges it so is a hold -/
theorem what_turns_is_a_hold {f : C.X → C.X} (ρ : Equiv.Perm S) (t : S → Bool) (h : ∀ x, C.reads (f x) = turn ρ t (C.reads x)) : HoldM C f := by
  have nt : ∀ (P : List C.X) i, net' ((P.map f).map C.reads) i = sgn (!t i) * net' (P.map C.reads) (ρ i) := fun P i => by
    induction P with
    | nil => simp [net']
    | cons x P ih =>
      simp only [net', List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, h, mul_add]; congr 1
      simp only [turn]; cases C.reads x (ρ i) <;> cases t i <;> simp [sgn]
  refine fun P P' => ⟨fun e i => by rw [nt, nt, e], fun e i => ?_⟩
  have := e (ρ.symm i); rw [nt, nt, ρ.apply_symm_apply] at this
  exact mul_left_cancel₀ (by rcases sgn_cases (!t (ρ.symm i)) with c | c <;> rw [c] <;> decide) this

variable {C}

omit [Fintype S] [DecidableEq S] in
theorem paired_alike {n : ℕ} (e : S ≃ Fin n × Bool) (P P' : List C.X) : Alike (paired C e) P P' ↔ AlikeM C P P' := by
  have t : ∀ (P : List C.X) i, net (P.map (paired C e).reads) i = net' (P.map C.reads) (e.symm i) := fun P i => by
    induction P with
    | nil => rfl
    | cons x P ih => simp only [net, net', List.map_cons, List.sum_cons] at ih ⊢; exact congrArg₂ (· + ·) rfl ih
  exact ⟨fun h i => by have := h (e i); rwa [t, t, e.symm_apply_apply] at this, fun h i => by rw [t, t]; exact h _⟩

omit [Fintype S] [DecidableEq S] in
theorem a_table_goes_with_what_goes_in_places [Fintype S] (A : S → S → ℝ) (ρ : Equiv.Perm S) (t : S → Bool) (h : ∀ p q, A (ρ p) (ρ q) = sg (t p) * sg (t q) * A p q) (o o' : S → Bool) :
    both A (turn ρ t o) (turn ρ t o') = both A o o' := by
  unfold both
  rw [← Equiv.sum_comp ρ fun p => ∑ q, A p q * sg (o p) * sg (o' q)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Equiv.sum_comp ρ fun q => A (ρ p) q * sg (o (ρ p)) * sg (o' q)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [h p q]; simp only [turn, sg_xor]
  have a := sg_mul_self (t p); have b := sg_mul_self (t q)
  ring

/-- **2. Its marks fall in pairs, and on each the knock is the ring's.** -/
theorem the_marks_fall_in_rings {k : List C.Step} (hk : CommonKnock C k) (hw : Whole C) :
    ∃ (n : ℕ) (e : S ≃ Fin n × Bool), ∀ x, C.reads (C.run k x) ∘ e.symm = cknock (C.reads x ∘ e.symm) := by
  obtain ⟨π, s, hπ⟩ := every_hold_rearranges_the_list C hk.hold
  have goes : ∀ v, HoldM C (C.run v) → ∀ ρ t, (∀ x, C.reads (C.run v x) = turn ρ t (C.reads x)) → GoesWith π s ρ t := fun v hv ρ t h o => by
    obtain ⟨x, rfl⟩ := C.every o
    rw [← hπ, ← h, ← h, ← hπ, hk.common v hv]
  have three := only_three_knocks π s fun A symm inv => hw.onePiece A symm fun v hv x y => by
    obtain ⟨ρ, t, h⟩ := every_hold_rearranges_the_list C hv
    rw [h, h]; exact a_table_goes_with_what_goes_in_places A ρ t (inv ρ t (goes v hv ρ t h)) _ _
  obtain ⟨p, q, ne, c, hc⟩ := hk.across
  have moves : π p = q := by
    by_contra no
    obtain ⟨x, hx⟩ := C.every fun _ => true
    obtain ⟨y, hy⟩ := C.every fun r => decide (r ≠ q)
    have a := hc x; have b := hc y
    rw [hπ, hx] at a; rw [hπ, hy] at b
    simp only [turn, ne_eq, not_true_eq_false, decide_false, no, not_false_eq_true, decide_true] at a b
    rw [a] at b; cases c <;> simp at b
  have twice : TwiceIsOver π s := by
    rcases three with h0 | h1 | t
    · exact absurd ((bare_in_places π s (Or.inl h0) p p).1) (by rw [moves]; exact ne)
    · exact absurd ((bare_in_places π s (Or.inr h1) p p).1) (by rw [moves]; exact ne)
    · exact t
  obtain ⟨n, e, he⟩ := a_knock_whose_double_turns_all_over_makes_rings π s twice
  refine ⟨n, e, fun x => ?_⟩
  have := he (C.reads x ∘ e.symm)
  have c : (C.reads x ∘ e.symm) ∘ e = C.reads x := by funext i; simp
  rw [c] at this
  rw [hπ, this]; funext i; simp

omit [Fintype S] [DecidableEq S] in
theorem paired_hold {n : ℕ} (e : S ≃ Fin n × Bool) {k : List C.Step} (hk : CommonKnock C k) (he : ∀ x, C.reads (C.run k x) ∘ e.symm = cknock (C.reads x ∘ e.symm)) (v : List C.Step) :
    IsHold (paired C e) ((paired C e).run v) ↔ HoldM C (C.run v) := by
  constructor
  · intro h P P'; rw [← paired_alike e, ← paired_alike e]; exact h.neither P P'
  · intro h
    refine ⟨fun P P' => (paired_alike e P P').trans ((h P P').trans (paired_alike e _ _).symm), fun x y r => ?_⟩
    have r' : C.reads y = C.reads (C.run k x) := by
      have : C.reads y ∘ e.symm = C.reads (C.run k x) ∘ e.symm := r.trans (he x).symm
      funext i; simpa using congrFun this (e i)
    have : C.reads (C.run v y) = C.reads (C.run v (C.run k x)) := (alikeM_one C _ _).1 ((h [y] [C.run k x]).1 ((alikeM_one C _ _).2 r'))
    show C.reads (C.run v y) ∘ e.symm = cknock (C.reads (C.run v x) ∘ e.symm)
    rw [this, ← hk.common v h x, he]

theorem phases_from_marks {n : ℕ} (o : Outs n) (r : Fin n) : phases o r = ∑ b : Bool, part b * (sg (o (r, b)) : ℂ) := by
  simp only [Fintype.sum_bool, phases, part]
  cases o (r, false) <;> cases o (r, true) <;> simp [ph, sg] <;> ring

omit [DecidableEq S] in
/-- **3. One piece between marks is one piece between rings.** -/
theorem one_piece_between_rings {n : ℕ} (e : S ≃ Fin n × Bool) {k : List C.Step} (hk : CommonKnock C k)
    (he : ∀ x, C.reads (C.run k x) ∘ e.symm = cknock (C.reads x ∘ e.symm)) (hw : Whole C) : OnePiece (holdsIn (paired C e)) := by
  have among : ∀ v, HoldM C (C.run v) → ∃ w ∈ holdsIn (paired C e), ∀ x, phases (C.reads (C.run v x) ∘ e.symm) = ract w *ᵥ phases (C.reads x ∘ e.symm) := fun v hv => by
    obtain ⟨w, hw, h⟩ := every_hold_is_among_them (paired C e) v ((paired_hold e hk he v).2 hv)
    refine ⟨w, hw, fun x => ?_⟩
    rw [← a_run_does_what_its_matrix_does]; exact congrArg phases (h x)
  -- first a matrix that is its own reverse
  have herm : ∀ M : Matrix (Fin n) (Fin n) ℂ, Mᴴ = M → (∀ w ∈ holdsIn (paired C e), ract w * M = M * ract w) → ∃ c : ℂ, M = c • 1 := fun M hM hc => by
    have hMe : ∀ a b, star (M a b) = M b a := fun a b => by rw [← conjTranspose_apply, hM]
    let A : S → S → ℝ := fun p q => (star (part (e p).2) * M (e p).1 (e q).1 * part (e q).2).re
    have value : ∀ x y : C.X, both A (C.reads x) (C.reads y) = (star (phases (C.reads x ∘ e.symm)) ⬝ᵥ (M *ᵥ phases (C.reads y ∘ e.symm))).re := fun x y => by
      unfold both
      rw [← Equiv.sum_comp e.symm]
      simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [← Equiv.sum_comp e.symm (fun q => A _ q * _ * _), Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun r' _ => ?_
      simp only [phases_from_marks, Fintype.sum_bool, A, Equiv.apply_symm_apply, Function.comp_apply, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
      simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    have symm : ∀ p q, A p q = A q p := fun p q => by
      show (star (part (e p).2) * M (e p).1 (e q).1 * part (e q).2).re = (star (part (e q).2) * M (e q).1 (e p).1 * part (e p).2).re
      rw [← hMe (e p).1 (e q).1, ← Complex.conj_re, ← Complex.star_def, star_mul', star_mul', star_star]
      congr 1; ring
    obtain ⟨c, dg, off⟩ := hw.onePiece A symm fun v hv x y => by
      obtain ⟨w, hw, h⟩ := among v hv
      rw [value, value, h, h, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← hc w hw, ← Matrix.mul_assoc, ract_unitary, Matrix.one_mul]
    have at_ : ∀ r b r' b', A (e.symm (r, b)) (e.symm (r', b')) = (star (part b) * M r r' * part b').re := fun r b r' b' => by simp only [A, Equiv.apply_symm_apply]
    refine ⟨((2 * c : ℝ) : ℂ), ?_⟩
    ext a b
    by_cases ab : a = b
    · subst ab
      have d := dg (e.symm (a, true)); rw [at_] at d
      have im : (M a a).im = 0 := by have := congrArg Complex.im (hMe a a); simp at this; linarith
      rw [Matrix.smul_apply, one_apply_eq]
      apply Complex.ext
      · simp [part, im] at d ⊢; linarith
      · simp [im]
    · have ne : ∀ x y, e.symm (a, x) ≠ e.symm (b, y) := fun x y h => ab (congrArg Prod.fst (e.symm.injective h))
      have u := off _ _ (ne true true); have v := off _ _ (ne false true)
      rw [at_] at u v
      rw [Matrix.smul_apply, one_apply_ne ab, smul_zero]
      simp [part] at u v
      apply Complex.ext
      · simp; linarith
      · simp; linarith
  intro M hc
  have hc' : ∀ w ∈ holdsIn (paired C e), ract w * Mᴴ = Mᴴ * ract w := fun w hw => by
    have h := congrArg conjTranspose (hc w hw)
    rw [conjTranspose_mul, conjTranspose_mul] at h
    have u := ract_unitary w
    have u' : ract w * (ract w)ᴴ = 1 := mul_eq_one_comm.1 u
    calc ract w * Mᴴ = ract w * (Mᴴ * (ract w)ᴴ) * ract w := by rw [Matrix.mul_assoc, Matrix.mul_assoc, u, Matrix.mul_one]
      _ = Mᴴ * ract w := by rw [h, ← Matrix.mul_assoc, u', Matrix.one_mul]
  obtain ⟨c, h1⟩ := herm (M + Mᴴ) (by rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]) fun w hw => by rw [Matrix.mul_add, Matrix.add_mul, hc w hw, hc' w hw]
  obtain ⟨d, h2⟩ := herm (Complex.I • (Mᴴ - M)) (by
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]) fun w hw => by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hc w hw, hc' w hw]
  refine ⟨(c + Complex.I * d) / 2, ?_⟩
  ext a b
  have x := congrFun (congrFun h1 a) b
  have y := congrFun (congrFun h2 a) b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at x y ⊢
  linear_combination (1 / 2) * x + (Complex.I / 2) * y - (1 / 2) * (Mᴴ a b - M a b) * Complex.I_mul_I

theorem the_knock_on_numbers {n : ℕ} (o : Outs n) : cknock o = doneTo (holdsOf (APFSib.FewerMoves.round n 1)) o := by
  apply phases_tell_all
  rw [a_run_does_what_its_matrix_does, APFSib.FewerMoves.round_num, pow_one, smul_mulVec, one_mulVec]
  funext r
  simp only [phases, cknock, Pi.smul_apply, smul_eq_mul, Bool.not_false, Bool.not_true, Bool.xor_true, Bool.xor_false]
  cases o (r, false) <;> cases o (r, true) <;> simp [ph]

/-- **The general result.** Any context of marks, whatever it is made of. Let it have a common knock that at one place takes what another place had, and let it be whole. Then its marks
fall in pairs on which the knock is the ring's; every hold is what record 193 says; and every clause of `TheEnds` holds, with its own holds and no others. -/
theorem the_general_result [Nonempty S] (C : Marks S) {k : List C.Step} (hk : CommonKnock C k) (hw : Whole C) :
    ∃ (n : ℕ) (e : S ≃ Fin n × Bool), 0 < n ∧ (∀ x, C.reads (C.run k x) ∘ e.symm = cknock (C.reads x ∘ e.symm)) ∧
      (∀ v, HoldM C (C.run v) → Says193 (paired C e) v) ∧
      ∀ (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o), TheEnds (holdsIn (paired C e)) eps heps T hT := by
  obtain ⟨n, e, he⟩ := the_marks_fall_in_rings hk hw
  have hn : 0 < n := by obtain ⟨p⟩ := ‹Nonempty S›; exact Nat.pos_of_ne_zero fun h => by subst h; exact (e p).1.elim0
  have nlo : NothingLeftOut (paired C e) := fun u hu x h => hw.nothingLeftOut u ((paired_hold e hk he u).1 hu) x (by
    have h' : C.reads (C.run u x) ∘ e.symm = C.reads x ∘ e.symm := h
    funext i
    have := congrFun h' (e i)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at this; exact this)
  refine ⟨n, e, hn, he, fun v hv => what_record_193_says_of_a_hold (paired C e) nlo v ((paired_hold e hk he v).2 hv), fun eps heps T hT => ?_⟩
  refine (the_ends_hold_exactly_when_it_is_one_piece (paired C e) hn ⟨APFSib.FewerMoves.round n 1, ⟨k, (paired_hold e hk he k).2 hk.hold, fun x => (he x).trans (the_knock_on_numbers _)⟩,
    by rw [APFSib.FewerMoves.round_num, pow_one]⟩ eps heps T hT).2 ⟨one_piece_between_rings e hk he hw, fun o => ?_⟩
  obtain ⟨x, hx⟩ := (paired C e).every fun _ => true
  obtain ⟨y, hy⟩ := (paired C e).every o
  obtain ⟨v, hv, h⟩ := hw.reached x y
  obtain ⟨w, hw', h'⟩ := every_hold_is_among_them (paired C e) v ((paired_hold e hk he v).2 hv)
  exact ⟨w, hw', by rw [← hx, ← h', ← hy]; exact congrArg (· ∘ e.symm) h⟩

theorem a_vector_is_told (a : S → ℝ) (h : ∀ o : S → Bool, ∑ p, a p * sg (o p) = 0) (p : S) : a p = 0 := by
  have x := h fun _ => false
  have y := h fun q => decide (q = p)
  have e : ∀ q, a q * sg (decide (q = p)) = a q - 2 * (if q = p then a q else 0) := fun q => by by_cases c : q = p <;> simp [c, sg]; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true] at y
  simp only [sg, Bool.false_eq_true, if_false, mul_one] at x
  linarith

theorem a_table_is_told (A : S → S → ℝ) (h : ∀ o o', both A o o' = 0) (p q : S) : A p q = 0 := by
  refine a_vector_is_told (fun q => A p q) (fun o' => ?_) q
  refine a_vector_is_told (fun p => ∑ q, A p q * sg (o' q)) (fun o => ?_) p
  rw [← h o o']; unfold both
  exact Finset.sum_congr rfl fun p _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ => by ring

theorem what_a_table_does_in_places (A : S → S → ℝ) (ρ : Equiv.Perm S) (t : S → Bool) (h : ∀ o o', both A (turn ρ t o) (turn ρ t o') = both A o o') (p q : S) :
    A (ρ p) (ρ q) = sg (t p) * sg (t q) * A p q := by
  let B : S → S → ℝ := fun p q => sg (t (ρ.symm p)) * sg (t (ρ.symm q)) * A (ρ.symm p) (ρ.symm q)
  have b : ∀ o o', both A (turn ρ t o) (turn ρ t o') = both B o o' := fun o o' => by
    unfold both
    rw [← Equiv.sum_comp ρ fun p => ∑ q, B p q * sg (o p) * sg (o' q)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp ρ fun q => B (ρ p) q * sg (o (ρ p)) * sg (o' q)]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [B, turn, sg_xor, Equiv.symm_apply_apply]; ring
  have z := a_table_is_told (fun p q => A p q - B p q) (fun o o' => by
    have := h o o'; rw [b] at this
    have d : both (fun p q => A p q - B p q) o o' = both A o o' - both B o o' := by
      unfold both; simp only [sub_mul, Finset.sum_sub_distrib]
    rw [d, this, sub_self]) (ρ p) (ρ q)
  have : A (ρ p) (ρ q) = B (ρ p) (ρ q) := sub_eq_zero.1 z
  rw [this]; simp only [B, Equiv.symm_apply_apply]

theorem as_marks_hold {n : ℕ} (F : Context n) {u : List F.Step} (h : IsHold F (F.run u)) : HoldM (asMarks F) ((asMarks F).run u) := h.neither

theorem every_run_reaches {n : ℕ} (F : Context n) (all : ∀ w : List (RMove n), ∃ u, ∀ x, F.reads (F.run u x) = doneTo (holdsOf w) (F.reads x)) (each : ∀ u, IsHold F (F.run u))
    (x y : F.X) : ∃ v, F.reads (F.run v x) = F.reads y := by
  obtain ⟨a, ha⟩ := APFSib.K2FixedClose.every_reading_is_prepared_by_a_run (F.reads x)
  obtain ⟨b, hb⟩ := APFSib.K2FixedClose.every_reading_is_prepared_by_a_run (F.reads y)
  obtain ⟨u, hu⟩ := all a; obtain ⟨v, hv⟩ := all b
  obtain ⟨u', hu', back⟩ := every_hold_has_a_way_back F u (each u)
  obtain ⟨H, hH⟩ := every_hold_rearranges_the_outputs F hu'
  obtain ⟨z, hz⟩ := F.every fun _ => true
  have at_ : F.reads (F.run u' x) = fun _ => true := by rw [hH, ← ha, ← hz, ← hu, ← hH, back]
  exact ⟨u' ++ v, by rw [run_app, hv, at_, hb]⟩

/-- **What meets the conditions.** A context of rings that has every run, each of them a hold, and that leaves nothing out, meets all of them, said of its marks. -/
theorem every_run_is_enough {n : ℕ} (hn : 0 < n) (F : Context n) (all : ∀ w : List (RMove n), ∃ u, ∀ x, F.reads (F.run u x) = doneTo (holdsOf w) (F.reads x))
    (each : ∀ u, IsHold F (F.run u)) (nlo : NothingLeftOut F) : (∃ k, CommonKnock (asMarks F) k) ∧ Whole (asMarks F) := by
  obtain ⟨k, hk⟩ := all (APFSib.FewerMoves.round n 1)
  have kn : ∀ x, F.reads (F.run k x) = cknock (F.reads x) := fun x => (hk x).trans (the_knock_on_numbers _).symm
  constructor
  · refine ⟨k, as_marks_hold F (each k), fun v _ x => ?_, (⟨0, hn⟩, true), (⟨0, hn⟩, false), by simp, false, fun x => ?_⟩
    · show F.reads (F.run k (F.run v x)) = F.reads (F.run v (F.run k x))
      rw [kn]; exact ((each v).knock x (F.run k x) (kn x)).symm
    · exact (congrFun (kn x) (⟨0, hn⟩, true)).trans (by simp [cknock, asMarks])
  · refine ⟨fun A symm inv => ?_, fun x y => ?_, fun v hv x h => nlo v (each v) x h⟩
    · -- the rings' knock, in places
      let π : Equiv.Perm (Fin n × Bool) := ⟨fun p => (p.1, !p.2), fun p => (p.1, !p.2), fun p => by simp, fun p => by simp⟩
      let s : Fin n × Bool → Bool := fun p => !p.2
      have ks : ∀ o : Outs n, turn π s o = cknock o := fun o => by funext ⟨r, b⟩; cases b <;> simp [turn, cknock, π, s]
      refine on_rings_what_no_hold_changes_is_only_a_number π s (fun o p => by rw [ks, ks]; exact the_rings_knock_done_twice_turns_all_over o p) A symm fun ρ t g => ?_
      -- whatever goes with the knock is a hold, and so a run, and so one of the context's own
      let W : Context n := { X := Outs n, reads := id, every := fun o => ⟨o, rfl⟩, Step := Unit, does := fun _ => id }
      have isH : IsHold W (turn ρ t) := by
        have nt : ∀ (P : List (Outs n)) i, net ((P.map (turn ρ t)).map W.reads) i = sgn (!t i) * net (P.map W.reads) (ρ i) := fun P i => by
          have e : ∀ o : Outs n, sgn (turn ρ t o i) = sgn (!t i) * sgn (o (ρ i)) := fun o => by simp only [turn]; cases o (ρ i) <;> cases t i <;> simp [sgn]
          simp only [net, List.map_map, Function.comp_def, W, id, e]; rw [List.sum_map_mul_left]
        refine ⟨fun P P' => ⟨fun h i => by rw [nt, nt, h], fun h i => ?_⟩, fun x y e => ?_⟩
        · have := h (ρ.symm i); rw [nt, nt, ρ.apply_symm_apply] at this
          exact mul_left_cancel₀ (by rcases sgn_cases (!t (ρ.symm i)) with c | c <;> rw [c] <;> decide) this
        · have := g x; rw [ks, ks] at this; show turn ρ t y = _; rw [show y = cknock x from e]; exact this
      obtain ⟨H, hH⟩ := every_hold_rearranges_the_outputs W isH
      obtain ⟨w, hw⟩ := APFSib.K2FixedClose.every_hold_is_a_run H
      obtain ⟨u, hu⟩ := all w
      refine what_a_table_does_in_places A ρ t fun o o' => ?_
      obtain ⟨x, rfl⟩ := F.every o; obtain ⟨y, rfl⟩ := F.every o'
      have tu : ∀ x, turn ρ t (F.reads x) = F.reads (F.run u x) := fun x => by rw [hu, hw]; exact hH _
      rw [tu, tu]; exact inv u (as_marks_hold F (each u)) x y
    · obtain ⟨v, h⟩ := every_run_reaches F all each x y
      exact ⟨v, as_marks_hold F (each v), h⟩

/-- **The drawn form with two movers meets every condition,** for any number of rings. -/
theorem the_drawn_form_is_whole (g : ℕ) : (∃ k, CommonKnock (asMarks (drawn (TheMoverDrawn.twoMovers g))) k) ∧ Whole (asMarks (drawn (TheMoverDrawn.twoMovers g))) :=
  every_run_is_enough (Nat.succ_pos g) _ (fun w => by obtain ⟨u, _, h⟩ := every_run_is_had _ (TheMoverDrawn.two_movers_reach_every_exchange g) w; exact ⟨u, h⟩)
    (every_run_there_is_a_hold _) (the_drawn_form_leaves_nothing_out _)

/-- **The one place is needed.** One bare mark, turned over in its own place: its step is a hold and goes with every hold, the context is whole, and its marks do not fall in pairs. -/
theorem a_bare_mark_is_whole_and_no_ring : HoldM bareMark (bareMark.run [()]) ∧ (∀ v x, bareMark.reads (bareMark.run [()] (bareMark.run v x)) = bareMark.reads (bareMark.run v (bareMark.run [()] x))) ∧
    Whole bareMark ∧ ¬ ∃ (n : ℕ), Nonempty (Unit ≃ Fin n × Bool) := by
  have h : HoldM bareMark (bareMark.run [()]) := what_turns_is_a_hold bareMark (Equiv.refl _) (fun _ => true) fun x => funext fun i => (Bool.xor_true (x i)).symm
  refine ⟨h, fun v x => ?_, ⟨fun A _ _ => ⟨A () (), fun _ => rfl, fun p q ne => absurd rfl ne⟩, fun x y => ?_, fun v _ x e => e⟩, ?_⟩
  · have : ∀ (v : List Unit) (x : Unit → Bool), bareMark.run v (fun i => !x i) = fun i => !(bareMark.run v x) i := fun v => by
      induction v with
      | nil => exact fun _ => rfl
      | cons s v ih => exact fun x => ih fun i => !x i
    exact (this v x).symm
  · by_cases c : x () = y ()
    · exact ⟨[], fun P P' => by rw [show bareMark.run [] = id from rfl, List.map_id, List.map_id], funext fun _ => c⟩
    · exact ⟨[()], h, funext fun _ => by show (!x ()) = y (); revert c; cases x () <;> cases y () <;> decide⟩
  · rintro ⟨n, ⟨e⟩⟩
    have := Fintype.card_congr e
    simp at this; omega

end APFSib.FromMarks

/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import PassedThereAndBack
import OneNumberLeft
import OwnMoments

/-!
**What the sentences on the order, the two sides and the rounds come to.**

1. The second route without (T2): the squares follow from the order of whole moments, that it's found at one strip and never where it hasn't been, *Apart*, *Noted*, and one balanced beam splitter that leaves everything as it was if it is passed there and back (`the_squares_there_and_back`).
2. The squares keep that sentence (`the_squares_pass`). It doesn't follow from the others: let a part `u` go by the squares and the rest by the number of moments. Then all the others hold, and of one that goes in at a strip and passes there and back, just `(1 + u) / 2` comes out there (`a_part_only`).
3. On the other road, by `Kept`, one single run settles it: it goes in at one strip and always comes out there (`one_run_settles_it`).
4. The order. Every rule that goes by the order goes by what is there, if something there has the number of the moment (`the_number_is_there`).
5. If it comes back to where it went in by what is done to it alone, then nothing else holds a trace of it (`it_has_left_nothing`), nor of which of two ways it went (`nothing_holds_the_way`).
6. A crossing made again may be left out of a whole run (`a_crossing_made_again`). A hop there and back may not, though it leaves the same page (`a_hop_made_again`).
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two.Back
open Simple (turn val)
variable {n : ℕ}

/-! ## 1. The squares -/

/-- **the squares, from what is found and one round that isn't noticed** -/
theorem the_squares_from {s : Runs n → Fin n → ℝ} (h : Found s) (nothing : ∀ (x : Runs n) i, NotAll x → x i = [] → s x i = 0)
    (round : ∀ (x : Runs n) i, NotAll x → s (Function.update x i (x i ++ cycle)) = s x) (four : 4 ≤ n) {x : Runs n} (x0 : NotAll x) (c : Fin n) : s x c = shares x c := by
  classical
  let u : Runs n → Fin n → ℝ := fun x => if NotAll x then s x else shares x
  have sq := the_squares_keep_them (n := n)
  have same : ∀ x y : Runs n, (∀ i, comesTo (x i) = comesTo (y i)) → (NotAll x ↔ NotAll y) := fun x y e => by unfold NotAll; simp only [e]
  have rules : NoTrace u := by
    refine ⟨fun x y p => ?_, fun x i hi => ?_, fun x i hi => ?_, fun x i hi => ?_, fun F c lost hc x => ?_⟩
    · have e := same x y fun i => ((p i).map val).sum_eq
      by_cases k : NotAll x
      · simp only [u, if_pos k, if_pos (e.1 k)]; exact h.order x y k p
      · simp only [u, if_neg k, if_neg fun h => k (e.2 h)]; exact sq.order x y p
    · have e := same (Function.update x i (x i ++ cycle)) x fun j => by
        by_cases ji : j = i
        · subst ji; rw [Function.update_self, comesTo_two, comesTo_cycle, add_zero]
        · rw [Function.update_of_ne ji]
      by_cases k : NotAll x
      · simp only [u, if_pos k, if_pos (e.2 k)]; exact round x i k
      · simp only [u, if_neg k, if_neg fun h => k (e.1 h)]; exact sq.round x i hi
    · by_cases k : NotAll x
      · simp only [u, if_pos k]; exact nothing x i k hi
      · simp only [u, if_neg k]; exact sq.nothing x i hi
    · have k : NotAll x := ⟨i, hi⟩
      simp only [u, if_pos k]; exact h.one x k
    · by_cases k : NotAll x
      · simp only [u, if_pos k, if_pos (still_there lost k)]; exact h.elsewhere F c lost hc x k
      · simp only [u, if_neg k, if_neg fun h => k (left_before lost h)]; exact sq.elsewhere F c lost hc x
  obtain ⟨i, hi⟩ := id x0
  have := rules.the_squares four x hi c
  simpa only [u, if_pos x0] using this

/-- **the second route, with nothing said of rounds** -/
theorem the_squares_there_and_back {s : Runs n → Fin n → ℝ} {t : Runs (n * 2) → Fin (n * 2) → ℝ} (apart : ApartW t) (noted : NotedW s t)
    (order : ∀ x y : Runs n, NotAll x → (∀ i, (x i).Perm (y i)) → s x = s y) (nothing : ∀ (x : Runs n) i, NotAll x → x i = [] → s x i = 0) (one : ∀ x : Runs n, NotAll x → ∑ o, s x o = 1)
    {d e : Fin n} (de : d ≠ e) (tb : ThereAndBack s d e) (four : 4 ≤ n) {x : Runs n} (x0 : NotAll x) (c : Fin n) : s x c = shares x c := by
  have h : Found s := ⟨order, one, fun F c lost hc x x0 => elsewhere_where_left apart noted F c lost hc x0⟩
  exact the_squares_from h nothing (fun x i x0 => h.a_round_leaves_nothing (by omega) de tb x0 i) four x0 c

/-! ## 2. It can be kept, and it doesn't follow from the others -/

theorem squares_found : Found (shares (n := n)) :=
  ⟨fun x y _ => the_squares_keep_them.order x y, fun x ⟨i, hi⟩ => the_squares_keep_them.one x i hi, fun F c lost hc x _ => the_squares_keep_them.elsewhere F c lost hc x⟩
theorem splitter_lossless (d e : Fin n) : NothingLost (splitter d e) := nothing_lost (N := 2) (by norm_num) fun z => by
  funext i; simp [splitter, sums, Doing.back, one_back, I_pow_three]; linear_combination (-z i) * I_mul_I
/-- **the squares keep it,** whatever two strips the splitter is between -/
theorem the_squares_pass (d e : Fin n) : ThereAndBack shares d e := fun x _ => by
  have : ∀ i, comesTo (allOf ((splitter d e).map Doing.back) (allOf (splitter d e) x) i) = 2 * comesTo (x i) := fun i => by
    rw [comesTo_allOf, show (fun i => comesTo (allOf (splitter d e) x i)) = _ from funext (comesTo_allOf _ x)]
    simp [splitter, sums, Doing.back, one_back, I_pow_three]; linear_combination (-comesTo (x i)) * I_mul_I
  funext o; unfold shares; simp only [this, normSq_mul, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (by simp)

/-- a part `u` of the times by the squares, and the rest by the number of moments -/
noncomputable def partly (u : ℝ) (x : Runs n) (o : Fin n) : ℝ := (1 - u) * balls x o + u * shares x o
theorem partly_found (u : ℝ) : Found (partly (n := n) u) ∧ ∀ (x : Runs n) i, x i = [] → partly u x i = 0 := by
  obtain ⟨b1, b2, b3, b4, _⟩ := balls_keep_all_but_the_round (n := n)
  have q := squares_found (n := n)
  refine ⟨⟨fun x y x0 p => ?_, fun x x0 => ?_, fun F c lost hc x x0 => ?_⟩, fun x i e => ?_⟩
  · funext o; unfold partly; rw [b1 x y p, q.order x y x0 p]
  · unfold partly; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, q.one x x0]; obtain ⟨i, hi⟩ := x0; rw [b3 x i hi]; ring
  · unfold partly; rw [b4 F c lost hc, q.elsewhere F c lost hc x x0]
  · unfold partly; rw [b2 x i e, the_squares_keep_them.nothing x i e]; ring

/-- one moment at `d`, and none elsewhere -/
def put_in (d : Fin n) : Runs n := Function.update (fun _ => []) d [(true, true)]
theorem put_in_left (d : Fin n) : NotAll (put_in d) := ⟨d, by simp [put_in, comesTo, val]; exact one_I⟩
theorem back_at {d e : Fin n} (de : d ≠ e) (i : Fin n) : (allOf ((splitter d e).map Doing.back) (allOf (splitter d e) (put_in d)) i).length = if i = d then 2 else if i = e then 2 else 0 := by
  rw [moments_of]
  simp only [splitter, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Doing.back, one_back, Equiv.symm_swap, moments_of, Equiv.Perm.coe_one, id, Equiv.swap_apply_self]
  by_cases a : i = d
  · subst a; simp [put_in, de.symm]
  · by_cases b : i = e
    · subst b; simp [put_in, a]
    · simp [put_in, a, b, Equiv.swap_apply_of_ne_of_ne a b]
/-- **just `(1 + u) / 2` of the times it comes out where it went in.** So with `u` less than one the sentence fails, and all the others hold -/
theorem a_part_only {d e : Fin n} (de : d ≠ e) (u : ℝ) : partly u (allOf ((splitter d e).map Doing.back) (allOf (splitter d e) (put_in d))) d = (1 + u) / 2 ∧ partly u (put_in d) d = 1 ∧
    (u ≠ 1 → ¬ ThereAndBack (partly u) d e) := by
  have one : ∀ q : Runs n → Fin n → ℝ, (∀ (x : Runs n) i, x i = [] → q x i = 0) → ∑ o, q (put_in d) o = 1 → q (put_in d) d = 1 := fun q hq h => by
    rwa [Finset.sum_eq_single d (fun o _ od => hq _ _ (by simp [put_in, od])) (by simp)] at h
  have s1 : shares (put_in d) d = 1 := one _ the_squares_keep_them.nothing (squares_found.one _ (put_in_left d))
  have p1 : partly u (put_in d) d = 1 := one _ (partly_found u).2 ((partly_found u).1.one _ (put_in_left d))
  have b : balls (allOf ((splitter d e).map Doing.back) (allOf (splitter d e) (put_in d))) d = 1 / 2 := by
    unfold balls; simp only [back_at de]
    have : ∑ i : Fin n, (if i = d then 2 else if i = e then 2 else 0 : ℕ) = 4 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d), ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨de.symm, Finset.mem_univ e⟩), Finset.sum_eq_zero fun i hi => by
        simp only [Finset.mem_erase] at hi; rw [if_neg hi.2.1, if_neg hi.1]]
      simp [de.symm]
    rw [this]; norm_num
  have a : partly u (allOf ((splitter d e).map Doing.back) (allOf (splitter d e) (put_in d))) d = (1 + u) / 2 := by
    unfold partly; rw [b, the_squares_pass d e _ (put_in_left d), s1]; ring
  refine ⟨a, p1, fun u1 tb => u1 ?_⟩
  have := congrFun (tb _ (put_in_left d)) d; rw [a, p1] at this; linarith

/-! ## 3. One run is enough, on the other road -/

/-- **It goes in at one strip, may go two ways, and always comes out where it went in.** With the rules of `Kept` this one run gives the squares, for every run -/
theorem one_run_settles_it {q : Runs n → Fin n → ℝ} (h : Kept q) (four : 4 ≤ n) {d e : Fin n} (de : d ≠ e)
    (out : q (allOf ((splitter d e).map Doing.back) (allOf (splitter d e) (put_in d))) d = 1) : ∀ y a b, q y a * normSq (comesTo (y b)) = q y b * normSq (comesTo (y a)) := by
  obtain ⟨v, v0, v1, hv⟩ := h.one_number_is_left four
  obtain ⟨X, hX⟩ : ∃ X, X = allOf ((splitter d e).map Doing.back) (allOf (splitter d e) (put_in d)) := ⟨_, rfl⟩
  have cd : comesTo (X d) = 2 * (1 + I) := by
    rw [hX, comesTo_allOf, show (fun i => comesTo (allOf (splitter d e) (put_in d) i)) = _ from funext (comesTo_allOf _ _)]
    simp [splitter, sums, Doing.back, one_back, I_pow_three, put_in, comesTo, val]; linear_combination (-(1 + I)) * I_mul_I
  have ce : comesTo (X e) = 0 := by
    rw [hX, comesTo_allOf, show (fun i => comesTo (allOf (splitter d e) (put_in d) i)) = _ from funext (comesTo_allOf _ _)]
    simp [splitter, sums, Doing.back, one_back, I_pow_three, put_in, comesTo, val, de.symm]
  have ld : (X d).length = 2 := by rw [hX, back_at de]; simp
  have le : (X e).length = 2 := by rw [hX, back_at de]; simp [de.symm]
  rw [← hX] at out
  have n8 : normSq (2 * (1 + I)) = 8 := by simp [normSq_apply]; norm_num
  have md : mix v (X d) = 2 + 2 * v := by rw [mix, cd, ld, n8]; push_cast; ring
  have me : mix v (X e) = 2 * (1 - v) := by rw [mix, ce, le]; simp; ring
  have sum := h.found_somewhere four hv X d (by rw [md]; positivity)
  have qe : q X e = 0 := by
    have k : q X d + q X e ≤ ∑ o, q X o := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d)]
      exact add_le_add le_rfl (Finset.single_le_sum (f := fun o => q X o) (fun o _ => h.share X o) (Finset.mem_erase.2 ⟨de.symm, Finset.mem_univ e⟩))
    linarith [h.share X e]
  have := hv X e d; rw [qe, out, me] at this
  have v1 : v = 1 := by linarith
  intro y a b
  have := hv y a b; simp only [mix, v1] at this; linarith

/-! ## 4. The order -/

/-- the moments of each strip, each with its number -/
def numbered (x : Runs n) : Fin n → List ((Bool × Bool) × ℕ) := fun i => (x i).zipIdx
/-- **What goes by the order goes by what is there, if something there has the number of the moment.** Any rule at all, of whatever sort, is a rule of the numbered moments that goes only by which there are, and how many times each -/
theorem the_number_is_there {α : Type*} [Nonempty α] (q : Runs n → α) : ∃ Q : (Fin n → List ((Bool × Bool) × ℕ)) → α, (∀ X Y, (∀ i, (X i).Perm (Y i)) → Q X = Q Y) ∧ ∀ x, Q (numbered x) = q x := by
  classical
  have inj : ∀ x y : Runs n, (∀ i, (numbered x i).Perm (numbered y i)) → x = y := fun x y p => funext fun i => List.ext_getElem? fun k => by
    refine Option.ext fun a => ?_
    have := (p i).mem_iff (a := (a, k))
    simpa [numbered, List.mem_zipIdx_iff_getElem?] using this
  refine ⟨fun X => if h : ∃ x : Runs n, ∀ i, (X i).Perm (numbered x i) then q h.choose else Classical.arbitrary α, fun X Y p => ?_, fun x => ?_⟩
  · have e : (∃ x : Runs n, ∀ i, (X i).Perm (numbered x i)) ↔ ∃ x : Runs n, ∀ i, (Y i).Perm (numbered x i) := ⟨fun ⟨x, h⟩ => ⟨x, fun i => (p i).symm.trans (h i)⟩, fun ⟨x, h⟩ => ⟨x, fun i => (p i).trans (h i)⟩⟩
    by_cases h : ∃ x : Runs n, ∀ i, (X i).Perm (numbered x i)
    · simp only [dif_pos h, dif_pos (e.1 h)]; congr 1
      exact inj _ _ fun i => (h.choose_spec i).symm.trans ((p i).trans ((e.1 h).choose_spec i))
    · simp only [dif_neg h, dif_neg fun k => h (e.2 k)]
  · have h : ∃ y : Runs n, ∀ i, (numbered x i).Perm (numbered y i) := ⟨x, fun _ => List.Perm.refl _⟩
    simp only [dif_pos h]; congr 1; exact (inj _ _ h.choose_spec).symm

/-! ## 5. Nothing holds which way it went -/

/-- **If it always comes out where it went in, nothing holds which way it went.** It has gone two ways, to `r` and to `r'`. Let whatever else there is stand at `w` for the one and at `w'` for the other. What brings it back loses nothing and leaves everything else alone. If it's never found but at `d`, however the rest stands, then `w` and `w'` are the same -/
theorem nothing_holds_the_way {W : Type*} [DecidableEq W] (g : Matrix (Fin n) (Fin n) ℂ) {N : ℂ} (N0 : N ≠ 0) (lossless : gᴴ * g = N • (1 : Matrix (Fin n) (Fin n) ℂ))
    {d r r' : Fin n} (rr : r ≠ r') {α β : ℂ} (α0 : α ≠ 0) (β0 : β ≠ 0) {w w' : W}
    (out : ∀ t u, t ≠ d → (if u = w then α * g t r else 0) + (if u = w' then β * g t r' else 0) = 0) : w = w' := by
  by_contra ne
  have a : ∀ t, t ≠ d → g t r = 0 := fun t td => by have := out t w td; simpa [ne, α0] using this
  have b : ∀ t, t ≠ d → g t r' = 0 := fun t td => by have := out t w' td; simpa [Ne.symm ne, β0] using this
  have ent : ∀ i j, (gᴴ * g) i j = ∑ t, star (g t i) * g t j := fun i j => by simp [Matrix.mul_apply, conjTranspose_apply]
  have e1 := ent r r; have e2 := ent r' r'; have e3 := ent r r'
  rw [Finset.sum_eq_single d (fun t _ td => by rw [a t td]; simp) (by simp), lossless] at e1 e3
  rw [Finset.sum_eq_single d (fun t _ td => by rw [b t td]; simp) (by simp), lossless] at e2
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne rr, smul_eq_mul, mul_one, mul_zero] at e1 e2 e3
  rcases mul_eq_zero.1 e3.symm with h | h
  · rw [h, zero_mul] at e1; exact N0 e1
  · rw [h, mul_zero] at e2; exact N0 e2

/-- **What comes back by what is done to it alone has left nothing elsewhere.** `ψ r u` is what strip `r` comes to with everything else at `u`. What is done then is done to the strips alone, and loses nothing. If it's never found but at `d`, however the rest stands, then the run had already left the two as two that have nothing in common: what the strips come to is the same for every `u`, but for one factor -/
theorem it_has_left_nothing {W : Type*} (g : Matrix (Fin n) (Fin n) ℂ) {N : ℂ} (N0 : N ≠ 0) (lossless : gᴴ * g = N • (1 : Matrix (Fin n) (Fin n) ℂ)) {d : Fin n} (ψ : Fin n → W → ℂ)
    (out : ∀ t u, t ≠ d → ∑ r, g t r * ψ r u = 0) : ∀ r r' u u', ψ r u * ψ r' u' = ψ r' u * ψ r u' := by
  have k : ∀ r u, N * ψ r u = star (g d r) * ∑ q, g d q * ψ q u := fun r u => by
    have e := congrFun (congrArg (fun M => M *ᵥ fun q => ψ q u) lossless) r
    rw [← mulVec_mulVec, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at e
    rw [← e, mulVec, dotProduct, Finset.sum_eq_single d (fun t _ td => by rw [show (g *ᵥ fun q => ψ q u) t = 0 from out t u td, mul_zero]) (by simp)]; rfl
  intro r r' u u'
  have a := k r u; have b := k r' u'; have c := k r' u; have e := k r u'
  refine mul_left_cancel₀ (mul_ne_zero N0 N0) ?_
  linear_combination (N * ψ r' u') * a + (star (g d r) * ∑ q, g d q * ψ q u) * b - (N * ψ r u') * c - (star (g d r') * ∑ q, g d q * ψ q u) * e

/-! ## 6. A crossing made again, and a hop made again -/
section Made
variable [Movers]

/-- a crossing at strip `a`: two steps -/
def cross (a : Fin n) : Run n := [.inl a, .inl a]
/-- **A crossing made again may be left out of a whole run,** wherever it is. The page left at the end is the same, and so is what the moments of every strip add up to -/
theorem a_crossing_made_again (u w : Run n) (a : Fin n) (v : Fin n → ℂ) : go (u ++ cross a ++ cross a ++ w) v = go (u ++ w) v ∧ own (u ++ cross a ++ cross a ++ w) v = own (u ++ w) v := by
  have g : ∀ v : Fin n → ℂ, go (cross a ++ cross a) v = v := fun v => by
    funext i; simp only [cross, go, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, act]
    split_ifs
    · linear_combination (I * I - 1) * v i * I_mul_I
    · rfl
  have o : ∀ v : Fin n → ℂ, own (cross a ++ cross a) v = 0 := fun v => by
    funext i; simp only [cross, List.cons_append, List.nil_append, own, act, Met, Pi.add_apply, Pi.zero_apply]
    split_ifs
    · linear_combination (I * v i + I * I * v i) * I_mul_I
    · simp
  rw [List.append_assoc u]
  constructor
  · rw [go_two, go_two, g, ← go_two]
  · rw [own_two, own_two, go_two, g, o, add_zero, ← own_two]
/-- **A hop there and back may not,** though the page it leaves is the same as if nothing had been done: each of the two strips has had what both had -/
theorem a_hop_made_again {c : Fin (Movers.many n)} {a b : Fin n} (ab : a ≠ b) (m1 : Movers.mv n c a = b) (m2 : Movers.mv n c b = a) (v : Fin n → ℂ) :
    own ([] : Run n) v a = 0 ∧ own ([.inr c, .inr c] : Run n) v a = v a + v b ∧ (go ([.inr c, .inr c] : Run n) v a = v a ∧ go ([.inr c, .inr c] : Run n) v b = v b) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · have met : Met a (.inr c : Simple.Step n (Movers.many n)) := by show Movers.mv n c a ≠ a; rw [m1]; exact ab.symm
    simp only [own, act, Pi.add_apply, Pi.zero_apply, if_pos met, m1, m2]; ring
  · simp [go, act, m1, m2]
  · simp [go, act, m1, m2]
end Made
end Minimal.Stages.Own.Two.Back
#print axioms Minimal.Stages.Own.Two.Back.the_squares_from
#print axioms Minimal.Stages.Own.Two.Back.the_squares_there_and_back
#print axioms Minimal.Stages.Own.Two.Back.the_squares_pass
#print axioms Minimal.Stages.Own.Two.Back.partly_found
#print axioms Minimal.Stages.Own.Two.Back.a_part_only
#print axioms Minimal.Stages.Own.Two.Back.one_run_settles_it
#print axioms Minimal.Stages.Own.Two.Back.the_number_is_there
#print axioms Minimal.Stages.Own.Two.Back.nothing_holds_the_way
#print axioms Minimal.Stages.Own.Two.Back.it_has_left_nothing
#print axioms Minimal.Stages.Own.Two.Back.a_crossing_made_again
#print axioms Minimal.Stages.Own.Two.Back.a_hop_made_again

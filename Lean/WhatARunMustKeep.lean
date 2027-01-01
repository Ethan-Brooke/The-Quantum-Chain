/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import TheOtherStrips

/-!
**What must be known of a run is its amplitude.** Two runs of at least two strips end in the same configuration. The same sequence of steps and exchanges is appended to both. Under the condition of `TheOtherStrips.lean` every strip is found equally often after both, for every such sequence after which neither amplitude vanishes, if and only if the two amplitudes agree (`needs_the_amplitude`).

One direction is Born's rule. For the other, up to three steps of one strip and up to three of another are sufficient. This does not say what the frequencies are: the same holds if the shares are proportional to a higher power of the squares (`same_for_every_power` in `AStripLeftAlone.lean`).
-/

set_option autoImplicit false
open Filter Topology
namespace Minimal.Stages.Own.Two.Traces.Keep
open Minimal.Stages.Own.Two.Often
open Minimal.Stages.Own.Two.Traces.OneForThree
open Simple (turn val)
variable {W : Often.World} {n : ℕ}

/-- the real and the imaginary part of the sum of a list -/
def re (l : List (Bool × Bool)) : ℤ := (l.map fun m => if m.1 then (1 : ℤ) else -1).sum
def im (l : List (Bool × Bool)) : ℤ := (l.map fun m => if m.2 then (1 : ℤ) else -1).sum

theorem comes (l : List (Bool × Bool)) : comesTo l = (re l : ℂ) + (im l : ℂ) * Complex.I := by
  induction l with
  | nil => simp [comesTo, re, im]
  | cons m l ih =>
    have h : comesTo (m :: l) = val m + comesTo l := by simp [comesTo]
    have a : re (m :: l) = (if m.1 then (1 : ℤ) else -1) + re l := by simp [re]
    have b : im (m :: l) = (if m.2 then (1 : ℤ) else -1) + im l := by simp [im]
    rw [h, ih, a, b]
    rcases m with ⟨p, q⟩; cases p <;> cases q <;> simp [val] <;> ring

/-- the squared modulus of the sum, an integer -/
def sq (l : List (Bool × Bool)) : ℤ := re l ^ 2 + im l ^ 2
theorem normSq_is (l : List (Bool × Bool)) : Complex.normSq (comesTo l) = (sq l : ℝ) := by
  rw [comes, Complex.normSq_apply]; simp [sq]; ring
theorem sq_nonneg' (l : List (Bool × Bool)) : 0 ≤ sq l := by unfold sq; positivity
theorem sq_pos (l : List (Bool × Bool)) : 0 < sq l ↔ comesTo l ≠ 0 := by
  rw [← Complex.normSq_pos, normSq_is]; norm_cast

/-- the further moments of a strip with the state `s` that is stepped `k` times -/
def on (s : Bool × Bool) (k : ℕ) : List (Bool × Bool) := (List.range k).map fun j => turn^[j + 1] s

/-- **The arithmetic.** `(p₁,p₂)` and `(e₁,e₂)` are two sums, relative to the center of the square that the four added sums form. If the squared distances from three of its corners are in one ratio, the two sums agree -/
theorem heart {p₁ p₂ e₁ e₂ q r : ℤ} (hq : 0 < q)
    (a : ((p₁ - 1) ^ 2 + p₂ ^ 2) * r = ((e₁ - 1) ^ 2 + e₂ ^ 2) * q) (b : ((p₁ + 1) ^ 2 + p₂ ^ 2) * r = ((e₁ + 1) ^ 2 + e₂ ^ 2) * q)
    (c : (p₁ ^ 2 + (p₂ - 1) ^ 2) * r = (e₁ ^ 2 + (e₂ - 1) ^ 2) * q) :
    p₁ = e₁ ∧ p₂ = e₂ := by
  have h1 : p₁ * r = e₁ * q := by linarith
  have h2 : p₂ * r = e₂ * q := by linarith
  have h3 : (p₁ ^ 2 + p₂ ^ 2 + 1) * r = (e₁ ^ 2 + e₂ ^ 2 + 1) * q := by linarith
  set D := p₁ ^ 2 + p₂ ^ 2 with hD
  set E := e₁ ^ 2 + e₂ ^ 2 with hE
  have h4 : D * r ^ 2 = E * q ^ 2 := by
    have : D * r ^ 2 = (p₁ * r) ^ 2 + (p₂ * r) ^ 2 := by rw [hD]; ring
    rw [this, h1, h2, hE]; ring
  have h5 : (r - q) * (E * q - r) = 0 := by linear_combination h4 - h3 * r
  have same : r = q := by
    rcases mul_eq_zero.mp h5 with h | h
    · linarith
    · have hEq : E * q = r := by linarith
      have k : D * E = 1 := by
        have : q * (D * E - 1) = 0 := by rw [← hEq] at h3; linear_combination h3
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hq.ne'
        · linarith
      have hE0 : 0 ≤ E := by rw [hE]; positivity
      have : E = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' k with ⟨-, h⟩ | ⟨-, h⟩
        · exact h
        · omega
      rw [this, one_mul] at hEq; exact hEq.symm
  rw [same] at h1 h2
  exact ⟨mul_right_cancel₀ hq.ne' h1, mul_right_cancel₀ hq.ne' h2⟩

theorem re_two (l m : List (Bool × Bool)) : re (l ++ m) = re l + re m := by simp [re]
theorem im_two (l m : List (Bool × Bool)) : im (l ++ m) = im l + im m := by simp [im]

/-- what no step, one, two and three steps add -/
theorem further (s : Bool × Bool) :
    (re (on s 0) = 0 ∧ im (on s 0) = 0) ∧
    (re (on s 1) = (if s.2 then -1 else 1) ∧ im (on s 1) = (if s.1 then 1 else -1)) ∧
    (re (on s 2) = (if s.2 then -1 else 1) + (if s.1 then -1 else 1) ∧ im (on s 2) = (if s.1 then 1 else -1) + (if s.2 then -1 else 1)) ∧
    (re (on s 3) = (if s.1 then -1 else 1) ∧ im (on s 3) = (if s.2 then -1 else 1)) := by
  rcases s with ⟨p, q⟩; cases p <;> cases q <;> decide

/-- **One strip.** If the squared moduli of two lists are in one ratio after each number of steps up to three, their sums agree -/
theorem strip {s : Bool × Bool} {l m : List (Bool × Bool)} {q r : ℤ} (hq : 0 < q)
    (h : ∀ j < 4, sq (l ++ on s j) * r = sq (m ++ on s j) * q) : comesTo l = comesTo m := by
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num); have h3 := h 3 (by norm_num)
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, a3, b3⟩ := further s
  simp only [sq, re_two, im_two, a0, b0, a1, b1, a2, b2, a3, b3] at h0 h1 h2 h3
  suffices re l = re m ∧ im l = im m by rw [comes, comes, this.1, this.2]
  rcases s with ⟨p, t⟩
  cases p <;> cases t <;> simp only [if_true, if_false, Bool.false_eq_true] at h0 h1 h2 h3
  · have := heart (r := r) (p₁ := re l + 1) (p₂ := im l) (e₁ := re m + 1) (e₂ := im m) hq (by linear_combination h0) (by linear_combination h2) (by linear_combination h1)
    exact ⟨by linarith [this.1], this.2⟩
  · have := heart (r := r) (p₁ := re l) (p₂ := im l - 1) (e₁ := re m) (e₂ := im m - 1) hq (by linear_combination h1) (by linear_combination h3) (by linear_combination h2)
    exact ⟨this.1, by linarith [this.2]⟩
  · have := heart (r := r) (p₁ := re l) (p₂ := im l + 1) (e₁ := re m) (e₂ := im m + 1) hq (by linear_combination h3) (by linear_combination h1) (by linear_combination h0)
    exact ⟨this.1, by linarith [this.2]⟩
  · have := heart (r := r) (p₁ := re l - 1) (p₂ := im l) (e₁ := re m - 1) (e₂ := im m) hq (by linear_combination h2) (by linear_combination h0) (by linear_combination h3)
    exact ⟨by linarith [this.1], this.2⟩

theorem sq_zero {l : List (Bool × Bool)} (h : ¬ 0 < sq l) : re l = 0 ∧ im l = 0 := by
  have := sq_nonneg' l
  have e : re l ^ 2 + im l ^ 2 = 0 := by unfold sq at *; omega
  have a := sq_nonneg (re l); have b := sq_nonneg (im l)
  exact ⟨pow_eq_zero_iff (two_ne_zero) |>.1 (by omega), pow_eq_zero_iff (two_ne_zero) |>.1 (by omega)⟩

/-- there is a number of steps after which neither of two sums vanishes -/
theorem something (s : Bool × Bool) (l m : List (Bool × Bool)) : ∃ j < 4, 0 < sq (l ++ on s j) ∧ 0 < sq (m ++ on s j) := by
  by_contra no
  push Not at no
  have k : ∀ j < 4, (re (l ++ on s j) = 0 ∧ im (l ++ on s j) = 0) ∨ (re (m ++ on s j) = 0 ∧ im (m ++ on s j) = 0) := fun j hj => by
    by_cases a : 0 < sq (l ++ on s j)
    · exact .inr (sq_zero (by have := no j hj a; omega))
    · exact .inl (sq_zero a)
  have h0 := k 0 (by norm_num); have h1 := k 1 (by norm_num); have h2 := k 2 (by norm_num); have h3 := k 3 (by norm_num)
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, a3, b3⟩ := further s
  simp only [re_two, im_two, a0, b0, a1, b1, a2, b2, a3, b3] at h0 h1 h2 h3
  rcases s with ⟨p, t⟩
  cases p <;> cases t <;> simp only [if_true, if_false, Bool.false_eq_true] at h0 h1 h2 h3 <;> omega

/-! ## Runs of any number of strips -/

/-- one operation: a step of a strip, or an exchange -/
inductive Op (n : ℕ) | step (a : Fin n) | swap (σ : Equiv.Perm (Fin n))
abbrev Page (n : ℕ) := Fin n → Bool × Bool
def act : Op n → Page n → Page n
  | .step a, p => fun c => if c = a then turn (p c) else p c
  | .swap σ, p => fun c => p (σ.symm c)
/-- does the operation move this strip? -/
def Moves : Op n → Fin n → Prop
  | .step a, c => c = a
  | .swap σ, c => σ c ≠ c
instance (o : Op n) (c : Fin n) : Decidable (Moves o c) := by cases o <;> unfold Moves <;> infer_instance
/-- the configuration at the end of a run -/
def last : List (Op n) → Page n → Page n
  | [], p => p
  | o :: w, p => last w (act o p)
/-- the moments of each strip: its state after each operation that moves it -/
def moments : List (Op n) → Page n → Runs n
  | [], _ => fun _ => []
  | o :: w, p => fun c => (if Moves o c then [act o p c] else []) ++ moments w (act o p) c

theorem last_two (u w : List (Op n)) (p : Page n) : last (u ++ w) p = last w (last u p) := by
  induction u generalizing p with
  | nil => rfl
  | cons o u ih => exact ih _
theorem moments_two (u w : List (Op n)) (p : Page n) (c : Fin n) : moments (u ++ w) p c = moments u p c ++ moments w (last u p) c := by
  induction u generalizing p with
  | nil => rfl
  | cons o u ih => simp only [List.cons_append, moments, last, ih, List.append_assoc]

theorem on_succ (s : Bool × Bool) (k : ℕ) : on s (k + 1) = turn s :: on (turn s) k := by
  simp only [on, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg₂ _ rfl (List.map_congr_left fun j _ => ?_)
  simp [Function.comp, Function.iterate_succ_apply]
theorem steps_of (a : Fin n) (k : ℕ) (p : Page n) (c : Fin n) :
    moments (List.replicate k (Op.step a)) p c = (if c = a then on (p c) k else []) ∧ (c ≠ a → last (List.replicate k (Op.step a)) p c = p c) := by
  induction k generalizing p with
  | zero => refine ⟨?_, fun _ => rfl⟩; split_ifs <;> rfl
  | succ k ih =>
    rw [List.replicate_succ]
    obtain ⟨i, j⟩ := ih (act (.step a) p)
    refine ⟨?_, fun h => ?_⟩
    · show (if c = a then [act (.step a) p c] else []) ++ _ = _
      rw [i]
      by_cases h : c = a
      · simp only [h, if_true, act, on_succ, List.singleton_append]
      · simp only [h, if_false, List.append_nil]
    · show last _ (act (.step a) p) c = p c
      rw [j h]; exact if_neg h

theorem notAll_iff (x : Runs n) : NotAll x ↔ ∃ a, 0 < sq (x a) := by simp only [sq_pos]; rfl

/-- **What must be known of a run.** Two runs of at least two strips end in the same configuration. They have the same amplitude if and only if every strip is found equally often after both, for every common sequence of further operations after which neither amplitude vanishes. -/
theorem needs_the_amplitude (one : OneThing W) (two : 2 ≤ n) (u v : List (Op n)) (p p' : Page n) (e : last u p = last v p') :
    (∀ (w : List (Op n)) (hx : NotAll (moments (u ++ w) p)) (hy : NotAll (moments (v ++ w) p')) (c : Fin n),
      AsOften (Often.part (W.found _ hx) c) (Often.part (W.found _ hy) c)) ↔ ∀ a, comesTo (moments u p a) = comesTo (moments v p' a) := by
  have born : ∀ (x y : Runs n) (hx : NotAll x) (hy : NotAll y) (c : Fin n), AsOften (Often.part (W.found x hx) c) (Often.part (W.found y hy) c) ↔ shares x c = shares y c := fun x y hx hy c => by
    have k := (one_thing_iff_born.mp one x hx c).sub (one_thing_iff_born.mp one y hy c)
    exact ⟨fun h => sub_eq_zero.mp (tendsto_nhds_unique k h), fun e => by rw [e, sub_self] at k; exact k⟩
  constructor
  · intro all a
    obtain ⟨b, hb⟩ : ∃ b : Fin n, b ≠ a := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 two
      exact exists_ne a
    set s := last u p with hs
    obtain ⟨j, -, jl, jm⟩ := something (s b) (moments u p b) (moments v p' b)
    refine strip (s := s a) (r := sq (moments v p' b ++ on (s b) j)) jl fun i _ => ?_
    let w : List (Op n) := List.replicate i (.step a) ++ List.replicate j (.step b)
    have goes : ∀ q : Page n, moments w q a = on (q a) i ∧ moments w q b = on (q b) j := fun q => by
      constructor
      · rw [moments_two, (steps_of a i q a).1, (steps_of b j _ a).1, if_pos rfl, if_neg hb.symm, List.append_nil]
      · rw [moments_two, (steps_of a i q b).1, (steps_of b j _ b).1, if_pos rfl, if_neg hb, List.nil_append, (steps_of a i q b).2 hb]
    have xa : moments (u ++ w) p a = moments u p a ++ on (s a) i := by rw [moments_two, (goes _).1]
    have xb : moments (u ++ w) p b = moments u p b ++ on (s b) j := by rw [moments_two, (goes _).2]
    have ya : moments (v ++ w) p' a = moments v p' a ++ on (s a) i := by rw [moments_two, (goes _).1, ← e]
    have yb : moments (v ++ w) p' b = moments v p' b ++ on (s b) j := by rw [moments_two, (goes _).2, ← e]
    have hx : NotAll (moments (u ++ w) p) := (notAll_iff _).2 ⟨b, by rw [xb]; exact jl⟩
    have hy : NotAll (moments (v ++ w) p') := (notAll_iff _).2 ⟨b, by rw [yb]; exact jm⟩
    have sa := (born _ _ hx hy a).1 (all w hx hy a)
    have sb := (born _ _ hx hy b).1 (all w hx hy b)
    have total : ∀ x : Runs n, NotAll x → 0 < ∑ c, Complex.normSq (comesTo (x c)) := fun x ⟨c, hc⟩ =>
      Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨c, Finset.mem_univ _, Complex.normSq_pos.2 hc⟩
    have tx := total _ hx; have ty := total _ hy
    rw [shares, shares, div_eq_div_iff tx.ne' ty.ne'] at sa sb
    rw [xa, ya, normSq_is, normSq_is] at sa
    rw [xb, yb, normSq_is, normSq_is] at sb
    set X := ∑ c, Complex.normSq (comesTo (moments (u ++ w) p c))
    set Y := ∑ c, Complex.normSq (comesTo (moments (v ++ w) p' c))
    have goal : ((sq (moments u p a ++ on (s a) i) : ℝ)) * sq (moments v p' b ++ on (s b) j) = (sq (moments v p' a ++ on (s a) i) : ℝ) * sq (moments u p b ++ on (s b) j) := by
      have k : (X * Y) * (((sq (moments u p a ++ on (s a) i) : ℝ)) * sq (moments v p' b ++ on (s b) j) - (sq (moments v p' a ++ on (s a) i) : ℝ) * sq (moments u p b ++ on (s b) j)) = 0 := by
        linear_combination (X * (sq (moments v p' b ++ on (s b) j) : ℝ)) * sa - (X * (sq (moments v p' a ++ on (s a) i) : ℝ)) * sb
      rcases mul_eq_zero.1 k with h | h
      · exact absurd h (mul_pos tx ty).ne'
      · linarith
    exact_mod_cast goal
  · intro same w hx hy c
    refine (born _ _ hx hy c).2 ?_
    have k : ∀ a, comesTo (moments (u ++ w) p a) = comesTo (moments (v ++ w) p' a) := fun a => by
      rw [moments_two, moments_two, e, comesTo_two, comesTo_two, same]
    simp only [shares, k]

end Minimal.Stages.Own.Two.Traces.Keep

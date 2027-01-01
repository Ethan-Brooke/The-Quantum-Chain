/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import UnlessAllCancels

/-!
# How two systems that start with nothing in common come to be entangled

Two systems have *nothing in common* if what the pair comes to is a number for the first's place times a number for the second's, a product state (`Separate`).

1. Whatever is done to each by itself, they still have nothing in common. Nor does it help to ask each of them, keep the answers, tell the other, and go on from there, as often as one likes (`telling_does_not_help`). Such answers may agree, as two gloves do, and never more strongly than that (`never_more_than_two`).
2. A step that touches both can do it. Let the turn go by where both are. It leaves nothing in common if and only if it is a turn for the one's place and a turn for the other's, added (`turns_that_add`). What counts is the turn round a square of four pairs of places (`round_the_square`). One device after the other adds. One inside the other multiplies, and that does it (`one_inside_the_other`).
3. How much they share (`howMuch`) is a number that whatever is done to each by itself leaves alone, if nothing is lost (`kept_by_the_first`, `kept_by_the_second`). For two places each it is the squared concurrence, and goes from 0 to 1. What they share, the one doesn't show by itself (`shared_or_shown`). One quarter turn where they meet gives 1/2, two give 1, three 1/2, and four nothing (`how_much_a_turn_gives`).
4. Taking note, as in `ElsewhereFromTwo`, is such a step (`taking_note_is_done`, `taking_note_shares`).
5. From both at one place, by mirrors and one half turn where they meet, one has 14/5 where two with nothing in common never give more than 2 (`from_nothing_to_the_strong_agreement`). One quarter turn already gives 12/5 (`one_quarter_turn_is_enough`).

That some step in nature touches both is not derived. In the path integral, 1 and 2 are the statement that independent actions add and that an interaction is a term that depends on both paths: R. P. Feynman and A. R. Hibbs, *Quantum Mechanics and Path Integrals*, Section 3-8.

*Words.* Two systems together are one system with a *place* for each pair of places, one of the first's and one of the second's. That is assumed here. In the paper it is the theorem on tensor products, for systems that are contained in a larger one. The other words are those of `WhatIsDoneElsewhere`.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two.Share
open Simple (turn val)
variable {a b : ℕ}

/-! ## 1. Nothing in common -/

/-- **nothing in common:** a number for the one's place times a number for the other's -/
def Separate (z : Fin (a * b) → ℂ) : Prop := ∃ (u : Fin a → ℂ) (v : Fin b → ℂ), ∀ i j, z (two i j) = u i * v j
/-- the same, told crosswise -/
theorem crosswise {z : Fin (a * b) → ℂ} : Separate z ↔ ∀ i i' j j', z (two i j) * z (two i' j') = z (two i j') * z (two i' j) := by
  constructor
  · rintro ⟨u, v, h⟩ i i' j j'; simp only [h]; ring
  · intro h
    by_cases e : ∃ i₀ j₀, z (two i₀ j₀) ≠ 0
    · obtain ⟨i₀, j₀, e⟩ := e
      refine ⟨fun i => z (two i j₀), fun j => z (two i₀ j) / z (two i₀ j₀), fun i j => ?_⟩
      rw [mul_div_assoc', eq_div_iff e]; exact h i i₀ j j₀
    · push Not at e
      exact ⟨0, 0, fun i j => by simp [e i j]⟩

theorem sums_first (F : List (Doing a)) (z : Fin (a * b) → ℂ) (i : Fin a) (j : Fin b) : sums (F.map (toFirst b)) z (two i j) = sums F (fun k => z (two k j)) i := by
  simp [sums, toFirst, List.map_map, Function.comp_def]
theorem sums_second (K : List (Doing b)) (z : Fin (a * b) → ℂ) (i : Fin a) (j : Fin b) : sums (K.map (toSecond a)) z (two i j) = sums K (fun k => z (two i k)) j := by
  simp [sums, toSecond, List.map_map, Function.comp_def]
theorem pair_first (F : List (Doing a)) (u : Fin a → ℂ) (v : Fin b → ℂ) {z : Fin (a * b) → ℂ} (h : ∀ i j, z (two i j) = u i * v j) (i : Fin a) (j : Fin b) :
    sums (F.map (toFirst b)) z (two i j) = sums F u i * v j := by
  rw [sums_first, show (fun k => z (two k j)) = v j • u from funext fun k => by simp [h, mul_comm], sums_smul, mul_comm]
theorem pair_second (K : List (Doing b)) (u : Fin a → ℂ) (v : Fin b → ℂ) {z : Fin (a * b) → ℂ} (h : ∀ i j, z (two i j) = u i * v j) (i : Fin a) (j : Fin b) :
    sums (K.map (toSecond a)) z (two i j) = u i * sums K v j := by
  rw [sums_second, show (fun k => z (two i k)) = u i • v from funext fun k => by simp [h], sums_smul]

/-- what is done to the first alone leaves nothing in common -/
theorem first_alone (F : List (Doing a)) {z : Fin (a * b) → ℂ} (h : Separate z) : Separate (sums (F.map (toFirst b)) z) := by
  obtain ⟨u, v, h⟩ := h; exact ⟨sums F u, v, pair_first F u v h⟩
theorem second_alone (K : List (Doing b)) {z : Fin (a * b) → ℂ} (h : Separate z) : Separate (sums (K.map (toSecond a)) z) := by
  obtain ⟨u, v, h⟩ := h; exact ⟨u, sums K v, pair_second K u v h⟩

/-! ## 2. Asking each, and telling the other -/

/-- **something planned for two who are apart:** do something to the one or to the other, or ask one of them which of two groups it's in, and let what comes after go by the answer -/
inductive Plan (a b : ℕ)
  | stop : Plan a b
  | first : List (Doing a) → Plan a b → Plan a b
  | second : List (Doing b) → Plan a b → Plan a b
  | askFirst : (Fin a → Bool) → (Bool → Plan a b) → Plan a b
  | askSecond : (Fin b → Bool) → (Bool → Plan a b) → Plan a b
/-- what may be left at the end, one for each set of answers -/
noncomputable def Plan.ends : Plan a b → (Fin (a * b) → ℂ) → List (Fin (a * b) → ℂ)
  | .stop, z => [z]
  | .first F p, z => p.ends (sums (F.map (toFirst b)) z)
  | .second K p, z => p.ends (sums (K.map (toSecond a)) z)
  | .askFirst γ p, z => (p false).ends (onlyAt (fun s => γ (firstOf s)) false z) ++ (p true).ends (onlyAt (fun s => γ (firstOf s)) true z)
  | .askSecond γ p, z => (p false).ends (onlyAt (fun s => γ (secondOf s)) false z) ++ (p true).ends (onlyAt (fun s => γ (secondOf s)) true z)

theorem asked_first (γ : Fin a → Bool) (g : Bool) {z : Fin (a * b) → ℂ} (h : Separate z) : Separate (onlyAt (fun s => γ (firstOf s)) g z) := by
  obtain ⟨u, v, h⟩ := h; exact ⟨fun i => if γ i = g then u i else 0, v, fun i j => by simp [onlyAt, h]⟩
theorem asked_second (γ : Fin b → Bool) (g : Bool) {z : Fin (a * b) → ℂ} (h : Separate z) : Separate (onlyAt (fun s => γ (secondOf s)) g z) := by
  obtain ⟨u, v, h⟩ := h; exact ⟨u, fun j => if γ j = g then v j else 0, fun i j => by simp [onlyAt, h]⟩
/-- **Telling doesn't help.** Whatever is done to each, whatever each is asked, and whatever they tell each other: whichever answers come, the two still have nothing in common -/
theorem telling_does_not_help (p : Plan a b) : ∀ {z : Fin (a * b) → ℂ}, Separate z → ∀ w ∈ p.ends z, Separate w := by
  induction p with
  | stop => intro z h w hw; simp only [Plan.ends, List.mem_singleton] at hw; exact hw ▸ h
  | first F p ih => intro z h w hw; exact ih (first_alone F h) w hw
  | second K p ih => intro z h w hw; exact ih (second_alone K h) w hw
  | askFirst γ p ih =>
    intro z h w hw; simp only [Plan.ends, List.mem_append] at hw
    exact hw.elim (ih false (asked_first γ false h) w) (ih true (asked_first γ true h) w)
  | askSecond γ p ih =>
    intro z h w hw; simp only [Plan.ends, List.mem_append] at hw
    exact hw.elim (ih false (asked_second γ false h) w) (ih true (asked_second γ true h) w)

/-- a yes or no question to one: do something, and look in which of two groups of places it is -/
structure YesNo (n : ℕ) where
  doings : List (Doing n)
  group : Fin n → Bool
def sign (g : Bool) : ℝ := if g then 1 else -1
/-- yes less no, of all -/
noncomputable def YesNo.less (A : YesNo a) (u : Fin a → ℂ) : ℝ := (∑ i, sign (A.group i) * normSq (sums A.doings u i)) / ∑ i, normSq (sums A.doings u i)
/-- how often the two answers are alike, less how often they are not, by the squares -/
noncomputable def agree (A : YesNo a) (B : YesNo b) (z : Fin (a * b) → ℂ) : ℝ :=
  (∑ i, ∑ j, sign (A.group i) * sign (B.group j) * normSq (sums (B.doings.map (toSecond a)) (sums (A.doings.map (toFirst b)) z) (two i j))) /
    ∑ i, ∑ j, normSq (sums (B.doings.map (toSecond a)) (sums (A.doings.map (toFirst b)) z) (two i j))
/-- two questions to each, the four agreements put together as Clauser, Horne, Shimony and Holt do -/
noncomputable def strength (A A' : YesNo a) (B B' : YesNo b) (z : Fin (a * b) → ℂ) : ℝ := agree A B z + agree A B' z + agree A' B z - agree A' B' z

theorem less_small (A : YesNo a) (u : Fin a → ℂ) : |A.less u| ≤ 1 := by
  have n0 : 0 ≤ ∑ i, normSq (sums A.doings u i) := Finset.sum_nonneg fun _ _ => normSq_nonneg _
  unfold YesNo.less; rw [abs_div, abs_of_nonneg n0]
  refine div_le_one_of_le₀ ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) n0
  rw [abs_mul, abs_of_nonneg (normSq_nonneg _)]
  have : |sign (A.group i)| = 1 := by unfold sign; split_ifs <;> simp
  rw [this, one_mul]
/-- with nothing in common, the agreement is the one's times the other's -/
theorem agree_apart (A : YesNo a) (B : YesNo b) {z : Fin (a * b) → ℂ} {u : Fin a → ℂ} {v : Fin b → ℂ} (h : ∀ i j, z (two i j) = u i * v j) : agree A B z = A.less u * B.less v := by
  have e : ∀ i j, sums (B.doings.map (toSecond a)) (sums (A.doings.map (toFirst b)) z) (two i j) = sums A.doings u i * sums B.doings v j :=
    pair_second B.doings _ v (pair_first A.doings u v h)
  unfold agree YesNo.less
  simp only [e, normSq_mul]
  rw [div_mul_div_comm, Finset.sum_mul_sum, Finset.sum_mul_sum]; congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem four_small {x x' y y' : ℝ} (hx : |x| ≤ 1) (hx' : |x'| ≤ 1) (hy : |y| ≤ 1) (hy' : |y'| ≤ 1) : |x * y + x * y' + x' * y - x' * y'| ≤ 2 := by
  have e : x * y + x * y' + x' * y - x' * y' = x * (y + y') + x' * (y - y') := by ring
  have s : |y + y'| + |y - y'| ≤ 2 := by
    rcases abs_cases (y + y') with h | h <;> rcases abs_cases (y - y') with k | k <;> rcases abs_le.1 hy with ⟨_, _⟩ <;> rcases abs_le.1 hy' with ⟨_, _⟩ <;> linarith [h.1, k.1]
  rw [e]
  calc _ ≤ |x * (y + y')| + |x' * (y - y')| := abs_add_le _ _
    _ ≤ 1 * |y + y'| + 1 * |y - y'| := by rw [abs_mul, abs_mul]; gcongr
    _ ≤ 2 := by linarith
theorem apart_two (A A' : YesNo a) (B B' : YesNo b) {z : Fin (a * b) → ℂ} (h : Separate z) : |strength A A' B B' z| ≤ 2 := by
  obtain ⟨u, v, h⟩ := h
  unfold strength; rw [agree_apart A B h, agree_apart A B' h, agree_apart A' B h, agree_apart A' B' h]
  exact four_small (less_small _ _) (less_small _ _) (less_small _ _) (less_small _ _)
/-- **Never more than two.** Let two that have nothing in common be prepared by any plan of doing, asking and telling, and let each end come as often as it may. Then two questions to each never give more than 2 -/
theorem never_more_than_two (p : Plan a b) (A A' : YesNo a) (B B' : YesNo b) {z : Fin (a * b) → ℂ} (h : Separate z) (often : (Fin (a * b) → ℂ) → ℝ) (pos : ∀ w, 0 ≤ often w) (all : ((p.ends z).map often).sum = 1) :
    |((p.ends z).map fun w => often w * strength A A' B B' w).sum| ≤ 2 := by
  have go : ∀ L : List (Fin (a * b) → ℂ), (∀ w ∈ L, Separate w) → |(L.map fun w => often w * strength A A' B B' w).sum| ≤ 2 * (L.map often).sum := by
    intro L; induction L with
    | nil => simp
    | cons w L ih =>
      intro H; simp only [List.map_cons, List.sum_cons]
      refine (abs_add_le _ _).trans ?_
      have one : |often w * strength A A' B B' w| ≤ 2 * often w := by
        rw [abs_mul, abs_of_nonneg (pos w), mul_comm]; exact mul_le_mul_of_nonneg_right (apart_two _ _ _ _ (H w (by simp))) (pos w)
      linarith [ih fun w hw => H w (by simp [hw])]
  simpa [all] using go _ (telling_does_not_help p h)

/-! ## 3. A turn that goes by where both are -/

/-- both stay where they are, and the whole makes `k i j` steps if the one is at `i` and the other at `j` -/
def turning (k : Fin a → Fin b → ℕ) : Doing (a * b) := ⟨1, fun s => k (firstOf s) (secondOf s)⟩
theorem turning_does (k : Fin a → Fin b → ℕ) (z : Fin (a * b) → ℂ) (i : Fin a) (j : Fin b) : sums [turning k] z (two i j) = I ^ k i j * z (two i j) := by simp [sums, turning]
theorem turning_loses_nothing (k : Fin a → Fin b → ℕ) : NothingLost [turning k] :=
  nothing_lost one_pos fun z => by
    funext s; simp only [sums, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Doing.back, turning, add_zero, Equiv.Perm.one_apply, one_back, Nat.cast_one, one_mul]
    rw [← mul_assoc, four_steps, one_mul]
theorem steps_alike (m n : ℕ) : (I : ℂ) ^ m = I ^ n ↔ m % 4 = n % 4 := by
  have red : ∀ m : ℕ, (I : ℂ) ^ m = I ^ (m % 4) := fun m => by conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, I_pow_four, one_pow, one_mul]
  rw [red m, red n]
  have hm := Nat.mod_lt m (show 0 < 4 by norm_num); have hn := Nat.mod_lt n (show 0 < 4 by norm_num)
  generalize m % 4 = p at *; generalize n % 4 = r at *
  interval_cases p <;> interval_cases r <;> simp [I_pow_three, Complex.ext_iff] <;> norm_num

/-- **Round the square.** Let two that have nothing in common be turned, and take four pairs of places where something is. They still cross alike if and only if the turns on the one diagonal add up to those on the other, but for whole rounds -/
theorem round_the_square (k : Fin a → Fin b → ℕ) {z : Fin (a * b) → ℂ} (h : Separate z) {i i' : Fin a} {j j' : Fin b} (h1 : z (two i j) ≠ 0) (h2 : z (two i' j') ≠ 0) :
    sums [turning k] z (two i j) * sums [turning k] z (two i' j') = sums [turning k] z (two i j') * sums [turning k] z (two i' j) ↔ (k i j + k i' j') % 4 = (k i j' + k i' j) % 4 := by
  have c := crosswise.1 h i i' j j'
  simp only [turning_does]
  rw [show I ^ k i j * z (two i j) * (I ^ k i' j' * z (two i' j')) = I ^ (k i j + k i' j') * (z (two i j) * z (two i' j')) by rw [pow_add]; ring,
    show I ^ k i j' * z (two i j') * (I ^ k i' j * z (two i' j)) = I ^ (k i j' + k i' j) * (z (two i j) * z (two i' j')) by rw [c, pow_add]; ring,
    mul_left_inj' (mul_ne_zero h1 h2), steps_alike]
/-- a turn leaves every two that have nothing in common so, if and only if there is no turn round any square -/
theorem no_turn_round (k : Fin a → Fin b → ℕ) : (∀ z : Fin (a * b) → ℂ, Separate z → Separate (sums [turning k] z)) ↔ ∀ i i' j j', (k i j + k i' j') % 4 = (k i j' + k i' j) % 4 := by
  constructor
  · intro h i i' j j'
    have s : Separate (fun _ : Fin (a * b) => (1 : ℂ)) := ⟨1, 1, by simp⟩
    exact (round_the_square k s one_ne_zero one_ne_zero).1 (crosswise.1 (h _ s) i i' j j')
  · intro h z hz; rw [crosswise]; intro i i' j j'
    by_cases h1 : z (two i j) * z (two i' j') = 0
    · have c := crosswise.1 hz i i' j j'
      simp only [turning_does]
      linear_combination I ^ k i j * I ^ k i' j' * h1 - I ^ k i j' * I ^ k i' j * (c.symm.trans h1)
    · exact (round_the_square k hz (left_ne_zero_of_mul h1) (right_ne_zero_of_mul h1)).2 (h i i' j j')
/-- **Turns that add.** That is so if and only if the turn is one for the first's place and one for the second's, added -/
theorem turns_that_add (k : Fin a → Fin b → ℕ) (i₀ : Fin a) (j₀ : Fin b) : (∀ z : Fin (a * b) → ℂ, Separate z → Separate (sums [turning k] z)) ↔ ∃ (f : Fin a → ℕ) (g : Fin b → ℕ), ∀ i j, k i j % 4 = (f i + g j) % 4 := by
  rw [no_turn_round]; constructor
  · intro h; exact ⟨fun i => k i j₀, fun j => k i₀ j + 3 * k i₀ j₀, fun i j => by have := h i i₀ j j₀; show k i j % 4 = (k i j₀ + (k i₀ j + 3 * k i₀ j₀)) % 4; omega⟩
  · rintro ⟨f, g, h⟩ i i' j j'; have := h i j; have := h i' j'; have := h i j'; have := h i' j; omega
/-- **One inside the other.** Let the turn be the one's number times the other's, as when a device's settings go by where the first is. Then they have nothing in common after, whatever they started from, if and only if the differences of the two, multiplied, always make whole rounds -/
theorem one_inside_the_other (f : Fin a → ℕ) (g : Fin b → ℕ) : (∀ z : Fin (a * b) → ℂ, Separate z → Separate (sums [turning fun i j => f i * g j] z)) ↔ ∀ i i' j j', (4 : ℤ) ∣ ((f i : ℤ) - f i') * ((g j : ℤ) - g j') := by
  rw [no_turn_round]
  refine forall_congr' fun i => forall_congr' fun i' => forall_congr' fun j => forall_congr' fun j' => ?_
  rw [show ((f i : ℤ) - f i') * ((g j : ℤ) - g j') = ((f i * g j + f i' * g j' : ℕ) : ℤ) - ((f i * g j' + f i' * g j : ℕ) : ℤ) by push_cast; ring]
  constructor
  · intro h; omega
  · intro h; omega

/-! ## 4. How much they share -/

/-- all that is there -/
noncomputable def size (z : Fin (a * b) → ℂ) : ℝ := ∑ s, normSq (z s)
/-- how far the crossings are from alike, all squares together -/
noncomputable def off (z : Fin (a * b) → ℂ) : ℝ := ∑ j, ∑ j', ∑ i, ∑ i', normSq (z (two i j) * z (two i' j') - z (two i j') * z (two i' j))
/-- **how much they share** -/
noncomputable def howMuch (z : Fin (a * b) → ℂ) : ℝ := off z / size z ^ 2

/-- the two share nothing exactly when the amplitudes are those of one alone beside the other alone -/
theorem nothing_shared {z : Fin (a * b) → ℂ} : off z = 0 ↔ Separate z := by
  have p : ∀ x : ℂ, 0 ≤ normSq x := normSq_nonneg
  rw [crosswise]; unfold off
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => p _]
  constructor
  · intro h i i' j j'
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => p _).1 (h j (Finset.mem_univ _)) j' (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => p _).1 h1 i (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => p _).1 h2 i' (Finset.mem_univ _)
    exact sub_eq_zero.1 (normSq_eq_zero.1 h3)
  · intro h j _; exact Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun i' _ => by rw [h i i' j j', sub_self, map_zero]

/-- how two lists of numbers stand to one another -/
noncomputable def stand {n : ℕ} (p r : Fin n → ℂ) : ℂ := ∑ i, star (p i) * r i
theorem stand_self {n : ℕ} (p : Fin n → ℂ) : stand p p = ((∑ i, normSq (p i) : ℝ) : ℂ) := by simp only [stand, as_a_product, ofReal_sum]
/-- Lagrange's identity -/
theorem lagrange {n : ℕ} (p r : Fin n → ℂ) : ∑ i, ∑ i', normSq (p i * r i' - r i * p i') = 2 * ((∑ i, normSq (p i)) * (∑ i, normSq (r i)) - normSq (stand p r)) := by
  have t : ∀ i i', normSq (p i * r i' - r i * p i') = normSq (p i) * normSq (r i') + normSq (r i) * normSq (p i') - 2 * ((star (star (p i) * r i)) * (star (p i') * r i')).re := fun i i' => by
    rw [normSq_sub, normSq_mul, normSq_mul]; congr 2
    rw [map_mul, star_mul, star_star]; congr 1; simp only [star_def]; ring
  have cross : ∑ i, ∑ i', ((star (star (p i) * r i)) * (star (p i') * r i')).re = normSq (stand p r) := by
    simp only [← Complex.re_sum]
    rw [← Finset.sum_mul_sum, ← star_sum, show (∑ i, star (p i) * r i) = stand p r from rfl, as_a_product, ofReal_re]
  simp only [t, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, cross]; ring
theorem off_is (z : Fin (a * b) → ℂ) : off z = ∑ j, ∑ j', 2 * ((∑ i, normSq (z (two i j))) * (∑ i, normSq (z (two i j'))) - normSq (stand (fun i => z (two i j)) fun i => z (two i j'))) :=
  Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => lagrange (fun i => z (two i j)) fun i => z (two i j')
/-- told by the other's places, it is the same -/
theorem off_other (z : Fin (a * b) → ℂ) : off z = ∑ i, ∑ i', 2 * ((∑ j, normSq (z (two i j))) * (∑ j, normSq (z (two i' j))) - normSq (stand (fun j => z (two i j)) fun j => z (two i' j))) := by
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => (lagrange (fun j => z (two i j)) fun j => z (two i' j)).symm]
  unfold off
  calc _ = ∑ j, ∑ i, ∑ j', ∑ i', normSq (z (two i j) * z (two i' j') - z (two i j') * z (two i' j)) := Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ i', ∑ j', normSq (z (two i j) * z (two i' j') - z (two i j') * z (two i' j)) := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ i', ∑ j, ∑ j', normSq (z (two i j) * z (two i' j') - z (two i j') * z (two i' j)) := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by rw [mul_comm (z (two i j')) (z (two i' j))]

/-- what loses nothing leaves how two lists stand to one another as it was, `N` times over -/
theorem stand_done {n : ℕ} {F : List (Doing n)} {N : ℕ} (hN : ∀ x s, comesTo (allOf (F.map Doing.back) (allOf F x) s) = N * comesTo (x s)) (x y : Runs n) : stand (amp (allOf F x)) (amp (allOf F y)) = N * stand (amp x) (amp y) := by
  have k := there_and_back F (amp x) (amp (allOf F y))
  have e1 : amp (allOf F x) = sums F (amp x) := funext fun s => comesTo_allOf F x s
  have e2 : sums (F.map Doing.back) (amp (allOf F y)) = fun s => N * amp y s := funext fun s => by
    have := hN y s; rw [comesTo_allOf] at this; exact this
  unfold stand; rw [e1, k, e2, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
theorem sizes_done {n : ℕ} {F : List (Doing n)} {N : ℕ} (hN : ∀ x s, comesTo (allOf (F.map Doing.back) (allOf F x) s) = N * comesTo (x s)) (x : Runs n) : ∑ s, normSq (amp (allOf F x) s) = N * ∑ s, normSq (amp x s) := whole hN x

/-- **How much they share is kept by whatever is done to the first alone,** if nothing is lost -/
theorem kept_by_the_first {F : List (Doing a)} (hF : NothingLost F) (x : Runs (a * b)) : howMuch (amp (allOf (F.map (toFirst b)) x)) = howMuch (amp x) := by
  obtain ⟨N, N0, hN⟩ := hF
  have c : ∀ j, (fun i => amp (allOf (F.map (toFirst b)) x) (two i j)) = amp (allOf F (column x j)) := fun j => funext fun i => by unfold amp; rw [first_does]
  have o : off (amp (allOf (F.map (toFirst b)) x)) = N ^ 2 * off (amp x) := by
    rw [off_is, off_is, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => ?_
    have s1 := sizes_done hN (column x j); have s2 := sizes_done hN (column x j')
    rw [c j, c j', stand_done hN, normSq_mul, normSq_natCast]
    rw [← c j] at s1; rw [← c j'] at s2
    rw [s1, s2]; change _ = _ * (2 * (_ * _ - normSq (stand (amp (column x j)) (amp (column x j'))))); unfold amp column; ring
  have t : size (amp (allOf (F.map (toFirst b)) x)) = N * size (amp x) := by
    unfold size; rw [all_pairs, all_pairs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have s1 := sizes_done hN (column x j); rw [← c j] at s1; exact s1
  have n0 : ((N : ℝ) ^ 2) ≠ 0 := by positivity
  unfold howMuch; rw [o, t, mul_pow, mul_div_mul_left _ _ n0]
/-- and to the second -/
theorem kept_by_the_second {K : List (Doing b)} (hK : NothingLost K) (x : Runs (a * b)) : howMuch (amp (allOf (K.map (toSecond a)) x)) = howMuch (amp x) := by
  obtain ⟨N, N0, hN⟩ := hK
  have c : ∀ i, (fun j => amp (allOf (K.map (toSecond a)) x) (two i j)) = amp (allOf K (row x i)) := fun i => funext fun j => by unfold amp; rw [second_does]
  have o : off (amp (allOf (K.map (toSecond a)) x)) = N ^ 2 * off (amp x) := by
    rw [off_other, off_other, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i' _ => ?_
    have s1 := sizes_done hN (row x i); have s2 := sizes_done hN (row x i')
    rw [c i, c i', stand_done hN, normSq_mul, normSq_natCast]
    rw [← c i] at s1; rw [← c i'] at s2
    rw [s1, s2]; change _ = _ * (2 * (_ * _ - normSq (stand (amp (row x i)) (amp (row x i'))))); unfold amp row; ring
  have t : size (amp (allOf (K.map (toSecond a)) x)) = N * size (amp x) := by
    unfold size; rw [all_pairs, all_pairs, Finset.sum_comm, Finset.sum_comm (f := fun j i => normSq (amp x (two i j))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have s1 := sizes_done hN (row x i); rw [← c i] at s1; exact s1
  have n0 : ((N : ℝ) ^ 2) ≠ 0 := by positivity
  unfold howMuch; rw [o, t, mul_pow, mul_div_mul_left _ _ n0]

/-- how well fringes show at the second by itself, at its two places -/
noncomputable def shown (z : Fin (2 * 2) → ℂ) : ℝ := 4 * normSq (stand (fun i => z (two i 0)) fun i => z (two i 1)) / size z ^ 2
/-- how much more often it's found at the one than at the other, squared -/
noncomputable def uneven (z : Fin (2 * 2) → ℂ) : ℝ := ((∑ i, normSq (z (two i 0))) - ∑ i, normSq (z (two i 1))) ^ 2 / size z ^ 2
/-- **What the two share, the one doesn't show by itself.** For two places each, how much they share, how well fringes show at the one, and how uneven its places are, add up to 1 -/
theorem shared_or_shown (z : Fin (2 * 2) → ℂ) (h : size z ≠ 0) : howMuch z + shown z + uneven z = 1 := by
  have e : size z = (∑ i, normSq (z (two i 0))) + ∑ i, normSq (z (two i 1)) := by unfold size; rw [all_pairs, Fin.sum_univ_two]
  have sym : normSq (stand (fun i => z (two i 1)) fun i => z (two i 0)) = normSq (stand (fun i => z (two i 0)) fun i => z (two i 1)) := by
    have : stand (fun i => z (two i 1)) (fun i => z (two i 0)) = star (stand (fun i => z (two i 0)) fun i => z (two i 1)) := by
      unfold stand; rw [star_sum]; exact Finset.sum_congr rfl fun i _ => by rw [star_mul, star_star, mul_comm]
    rw [this]; exact normSq_conj _
  have o : off z = 4 * ((∑ i, normSq (z (two i 0))) * (∑ i, normSq (z (two i 1))) - normSq (stand (fun i => z (two i 0)) fun i => z (two i 1))) := by
    rw [off_is]
    have two_of : ∀ f : Fin 2 → Fin 2 → ℝ, ∑ j, ∑ j', f j j' = f 0 0 + f 0 1 + (f 1 0 + f 1 1) := fun f => by simp only [Fin.sum_univ_two]
    rw [two_of fun j j' => 2 * ((∑ i, normSq (z (two i j))) * (∑ i, normSq (z (two i j'))) - normSq (stand (fun i => z (two i j)) fun i => z (two i j')))]
    simp only [sym, stand_self, normSq_ofReal]; ring
  unfold howMuch shown uneven
  rw [← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h), o, e]; ring
/-- so they share at most 1 -/
theorem at_most_one (z : Fin (2 * 2) → ℂ) : howMuch z ≤ 1 := by
  by_cases h : size z = 0
  · unfold howMuch; rw [h]; norm_num
  · have a : 0 ≤ shown z := div_nonneg (mul_nonneg (by norm_num) (normSq_nonneg _)) (sq_nonneg _)
    have b : 0 ≤ uneven z := div_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith [shared_or_shown z h]

theorem steps_apart (m n : ℕ) : normSq ((I : ℂ) ^ m - I ^ n) = ![0, 2, 4, 2] ⟨(m + 3 * n) % 4, Nat.mod_lt _ (by norm_num)⟩ := by
  rw [(steps_alike m (m % 4)).2 (Nat.mod_mod _ _).symm, (steps_alike n (n % 4)).2 (Nat.mod_mod _ _).symm]
  have e : (m + 3 * n) % 4 = (m % 4 + 3 * (n % 4)) % 4 := by omega
  simp only [e]
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h <;> rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with k | k | k | k <;>
    simp [h, k, normSq_apply, I_pow_three] <;> norm_num
/-- **How much a turn makes them share.** From each at both its places alike, it goes by the quarter turns round the square and nothing else: none gives nothing, one gives 1/2, two give 1, three give 1/2, and four are none -/
theorem how_much_a_turn_gives (k : Fin 2 → Fin 2 → ℕ) : howMuch (sums [turning k] fun _ : Fin (2 * 2) => (1 : ℂ)) = ![0, 1 / 2, 1, 1 / 2] ⟨(k 0 0 + k 1 1 + 3 * (k 0 1 + k 1 0)) % 4, Nat.mod_lt _ (by norm_num)⟩ := by
  have v : ∀ i j : Fin 2, sums [turning k] (fun _ : Fin (2 * 2) => (1 : ℂ)) (two i j) = I ^ k i j := fun i j => by rw [turning_does, mul_one]
  have s : size (sums [turning k] fun _ : Fin (2 * 2) => (1 : ℂ)) = 4 := by
    have h : ∀ r : ℕ, normSq ((I : ℂ) ^ r) = 1 := fun r => by rw [map_pow, normSq_I, one_pow]
    unfold size; rw [all_pairs]; simp only [v, h, Fin.sum_univ_two]; norm_num
  have o : off (sums [turning k] fun _ : Fin (2 * 2) => (1 : ℂ)) = 4 * normSq ((I : ℂ) ^ (k 0 0 + k 1 1) - I ^ (k 0 1 + k 1 0)) := by
    have n : ∀ p r : ℂ, normSq (p - r) = normSq (r - p) := fun p r => by rw [← normSq_neg, neg_sub]
    unfold off; simp only [v, Fin.sum_univ_two, pow_add]
    rw [mul_comm (I ^ k 0 1) (I ^ k 0 0), mul_comm (I ^ k 1 1) (I ^ k 1 0), mul_comm (I ^ k 1 0) (I ^ k 0 0), mul_comm (I ^ k 1 1) (I ^ k 0 1)]
    simp only [sub_self, map_zero, zero_add, add_zero, mul_comm (I ^ k 1 1) (I ^ k 0 0), mul_comm (I ^ k 1 0) (I ^ k 0 1)]
    rw [n (I ^ k 0 1 * I ^ k 1 0)]; ring
  unfold howMuch; rw [s, o, steps_apart]
  have hm := Nat.mod_lt (k 0 0 + k 1 1 + 3 * (k 0 1 + k 1 0)) (show 0 < 4 by norm_num)
  rcases (by omega : (k 0 0 + k 1 1 + 3 * (k 0 1 + k 1 0)) % 4 = 0 ∨ (k 0 0 + k 1 1 + 3 * (k 0 1 + k 1 0)) % 4 = 1 ∨ (k 0 0 + k 1 1 + 3 * (k 0 1 + k 1 0)) % 4 = 2 ∨ (k 0 0 + k 1 1 + 3 * (k 0 1 + k 1 0)) % 4 = 3) with e | e | e | e <;>
    simp [e] <;> norm_num

/-- `m` quarter turns if both are at their second places, and none elsewhere -/
def whereTheyMeet (m : ℕ) : Fin 2 → Fin 2 → ℕ := fun i j => if i = 1 ∧ j = 1 then m else 0
theorem quarter_turns_where_they_meet (m : ℕ) : howMuch (sums [turning (whereTheyMeet m)] fun _ : Fin (2 * 2) => (1 : ℂ)) = ![0, 1 / 2, 1, 1 / 2] ⟨m % 4, Nat.mod_lt _ (by norm_num)⟩ := by
  rw [how_much_a_turn_gives]; simp [whereTheyMeet]
/-- and how well fringes show at the one by itself goes the other way: 1, 1/2, 0, 1/2 -/
theorem fringes_go_and_come_back (m : ℕ) : shown (sums [turning (whereTheyMeet m)] fun _ : Fin (2 * 2) => (1 : ℂ)) = ![1, 1 / 2, 0, 1 / 2] ⟨m % 4, Nat.mod_lt _ (by norm_num)⟩ := by
  have v : ∀ i j : Fin 2, sums [turning (whereTheyMeet m)] (fun _ : Fin (2 * 2) => (1 : ℂ)) (two i j) = I ^ whereTheyMeet m i j := fun i j => by rw [turning_does, mul_one]
  have h : ∀ r : ℕ, normSq ((I : ℂ) ^ r) = 1 := fun r => by rw [map_pow, normSq_I, one_pow]
  have s : size (sums [turning (whereTheyMeet m)] fun _ : Fin (2 * 2) => (1 : ℂ)) ≠ 0 := by unfold size; rw [all_pairs]; simp only [v, h, Fin.sum_univ_two]; norm_num
  have u : uneven (sums [turning (whereTheyMeet m)] fun _ : Fin (2 * 2) => (1 : ℂ)) = 0 := by unfold uneven; simp only [v, h]; norm_num
  have t := shared_or_shown _ s
  rw [u, quarter_turns_where_they_meet] at t
  have e : shown (sums [turning (whereTheyMeet m)] fun _ : Fin (2 * 2) => (1 : ℂ)) = 1 - ![0, 1 / 2, 1, 1 / 2] ⟨m % 4, Nat.mod_lt _ (by norm_num)⟩ := by linarith
  rw [e]
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with k | k | k | k <;> simp [k] <;> norm_num
/-- **A meeting on opposite sides:** a quarter turn if the two are on opposite sides, and none if on the same. It gives the most there is -/
theorem a_meeting_on_opposite_sides : howMuch (sums [turning fun i j => if i = j then 0 else 1] fun _ : Fin (2 * 2) => (1 : ℂ)) = 1 := by
  rw [how_much_a_turn_gives]; simp

/-! ## 5. Taking note -/

/-- the second goes over to its other place if the first is at `c`, and stays if not -/
def note {n : ℕ} (c : Fin n) : Doing (n * 2) :=
  ⟨⟨fun s => two (firstOf s) (secondOf s + noteOf c (firstOf s)), fun s => two (firstOf s) (secondOf s + noteOf c (firstOf s)),
    fun s => by
      have : ∀ p r : Fin 2, p + r + r = p := by decide
      simp [this],
    fun s => by
      have : ∀ p r : Fin 2, p + r + r = p := by decide
      simp [this]⟩, fun _ => 0⟩
/-- **Taking note is one thing that is done to the two together** -/
theorem taking_note_is_done {n : ℕ} (c : Fin n) (x : Runs n) : allOf [note c] (beside (b := 2) 0 x) = noting c x := by
  funext s
  have : ∀ p r : Fin 2, (p + r = 0) = (p = r) := by decide
  simp [allOf, note, beside, noting, this]
/-- **and it makes them share,** if the first could be found there and could be found elsewhere -/
theorem taking_note_shares {n : ℕ} (c : Fin n) (x : Runs n) : Separate (amp (noting c x)) ↔ amp x c = 0 ∨ ∀ i, i ≠ c → amp x i = 0 := by
  have v : ∀ (i : Fin n) (j : Fin 2), amp (noting c x) (two i j) = if j = noteOf c i then amp x i else 0 := fun i j => by
    unfold amp; simp only [noting, first_two, second_two]; split_ifs <;> simp [comesTo]
  constructor
  · intro h
    by_contra e; push Not at e; obtain ⟨hc, i, ic, hi⟩ := e
    have := crosswise.1 h c i 1 0
    simp [v, noteOf, ic] at this; exact this.elim hc hi
  · rintro (h | h)
    · refine ⟨amp x, fun j => if j = 0 then 1 else 0, fun i j => ?_⟩
      rw [v]; by_cases ic : i = c
      · subst ic; simp [h]
      · simp [noteOf, ic]
    · refine ⟨amp x, fun j => if j = 1 then 1 else 0, fun i j => ?_⟩
      rw [v]; by_cases ic : i = c
      · subst ic; simp [noteOf]
      · simp [h i ic]

/-! ## 6. From nothing to the strong agreement -/

/-- both at their first places: one moment -/
def start : Runs (2 * 2) := fun s => if s = two 0 0 then [(true, true)] else []
def mirror : Fin 2 → Fin 2 → G := ![![1, 1], ![1, -1]]
/-- a mirror for each, a half turn where they meet, and a mirror for the second -/
def made : Runs (2 * 2) := allOf ((pattern mirror).map (toSecond 2)) (allOf [turning (whereTheyMeet 2)] (allOf ((pattern mirror).map (toSecond 2)) (allOf ((pattern mirror).map (toFirst 2)) start)))
theorem amp_done {n : ℕ} (F : List (Doing n)) (x : Runs n) : amp (allOf F x) = sums F (amp x) := funext fun s => comesTo_allOf F x s
theorem start_separate : Separate (amp start) := ⟨fun i => if i = 0 then 1 + I else 0, fun j => if j = 0 then 1 else 0, fun i j => by
  have : (two i j = two (0 : Fin 2) (0 : Fin 2)) ↔ i = 0 ∧ j = 0 := by revert i j; decide
  unfold amp start; simp only [this]; by_cases h : i = 0 <;> by_cases k : j = 0 <;> simp [h, k, comesTo, val]⟩
/-- it comes to sixteen times the state that `WhatIsDoneToOne` starts from -/
theorem made_is : amp made = (16 : ℂ) • amp alikeState := by
  have s0 : ∀ i j : Fin 2, amp start (two i j) = if i = 0 ∧ j = 0 then 1 + I else 0 := fun i j => by
    have : (two i j = two (0 : Fin 2) (0 : Fin 2)) ↔ i = 0 ∧ j = 0 := by revert i j; decide
    unfold amp start; simp only [this]; split_ifs <;> simp [comesTo, val]
  have k0 : ∀ i j : Fin 2, amp alikeState (two i j) = if i = j then 1 + I else 0 := fun i j => by unfold amp alikeState; simp only [first_two, second_two]; split_ifs <;> simp [comesTo, val]
  have n1 : num 1 = 1 := by simp [num]
  have n2 : num (-1) = -1 := by simp [num]
  funext s; obtain ⟨i, j, rfl⟩ : ∃ i j, s = two i j := ⟨firstOf s, secondOf s, (two_of s).symm⟩
  unfold made; simp only [amp_done, sums_second, sums_first, pattern_does, turning_does, Fin.sum_univ_two, s0, Pi.smul_apply, k0, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [mirror, whereTheyMeet, n1, n2] <;> ring

/-- a table and where one looks: yes at the second place -/
def table (K : Fin 2 → Fin 2 → G) : YesNo 2 := ⟨pattern K, fun i => decide (i = 1)⟩
/-- what the two come to after both are asked, in whole numbers -/
def both (K L W : Fin 2 → Fin 2 → G) (i j : Fin 2) : G := ∑ l, L j l * ∑ k, K i k * W k l
/-- for whole numbers, the agreement is a fraction of whole numbers -/
theorem agree_table (K L W : Fin 2 → Fin 2 → G) {z : Fin (2 * 2) → ℂ} {c : ℂ} (c0 : c ≠ 0) (h : ∀ i j, z (two i j) = c * num (W i j)) (u v : ℤ) (hu : ∑ i, ∑ j, (if i = j then 1 else -1) * sq (both K L W i j) = u) (hv : ∑ i, ∑ j, sq (both K L W i j) = v) :
    agree (table K) (table L) z = (u : ℝ) / v := by
  have w : ∀ i j, normSq (sums ((pattern L).map (toSecond 2)) (sums ((pattern K).map (toFirst 2)) z) (two i j)) = 16 * normSq c * (sq (both K L W i j) : ℝ) := fun i j => by
    have e : sums ((pattern L).map (toSecond 2)) (sums ((pattern K).map (toFirst 2)) z) (two i j) = 4 * c * num (both K L W i j) := by
      simp only [sums_second, sums_first, pattern_does, h, both, num_sum, num_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e, normSq_mul, normSq_mul, normSq_num]
    have h2 : normSq (4 : ℂ) = 16 := by simp; norm_num
    rw [h2]
  have sg : ∀ i j : Fin 2, sign (decide (i = 1)) * sign (decide (j = 1)) = (((if i = j then 1 else -1 : ℤ)) : ℝ) := by intro i j; fin_cases i <;> fin_cases j <;> simp [sign]
  have n0 : 16 * normSq c ≠ 0 := mul_ne_zero (by norm_num) (normSq_pos.2 c0).ne'
  unfold agree table; simp only [w, sg]
  rw [← hu, ← hv]; push_cast
  have pull : ∀ f : Fin 2 → Fin 2 → ℝ, ∑ i, ∑ j, 16 * normSq c * f i j = 16 * normSq c * ∑ i, ∑ j, f i j := fun f => by simp only [Finset.mul_sum]
  rw [pull, show (∑ i : Fin 2, ∑ j : Fin 2, (if i = j then (1 : ℝ) else -1) * (16 * normSq c * (sq (both K L W i j) : ℝ))) = 16 * normSq c * ∑ i, ∑ j, (if i = j then (1 : ℝ) else -1) * (sq (both K L W i j) : ℝ) by rw [← pull]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring, mul_div_mul_left _ _ n0]
/-- **From nothing to the strong agreement.** They start with nothing in common. Three mirrors, each to one alone, and one half turn where they meet. Then two questions to each give 14/5 -/
theorem from_nothing_to_the_strong_agreement : Separate (amp start) ∧ strength (table (askFirstOne false)) (table (askFirstOne true)) (table (askOther false)) (table (askOther true)) (amp made) = 14 / 5 := by
  refine ⟨start_separate, ?_⟩
  have w : ∀ i j, amp made (two i j) = 16 * (1 + I) * num (if i = j then 1 else 0) := fun i j => by
    rw [made_is]; unfold amp alikeState; simp only [Pi.smul_apply, first_two, second_two]; by_cases e : i = j <;> simp [e, comesTo, val, num]
  have c0 : (16 * (1 + I) : ℂ) ≠ 0 := mul_ne_zero (by norm_num) one_I
  unfold strength
  rw [agree_table _ _ (fun i j => if i = j then 1 else 0) c0 w 16 20 (by decide) (by decide), agree_table _ _ (fun i j => if i = j then 1 else 0) c0 w 16 20 (by decide) (by decide),
    agree_table _ _ (fun i j => if i = j then 1 else 0) c0 w 24 40 (by decide) (by decide), agree_table _ _ (fun i j => if i = j then 1 else 0) c0 w (-24) 40 (by decide) (by decide)]
  norm_num

/-- the first is asked where it is, or a slanted question; the second is given a mirror, or a mirror with a quarter turn -/
def slant : Fin 2 → Fin 2 → G := ![![⟨2, 1⟩, ⟨2, -1⟩], ![⟨2, 1⟩, ⟨-2, 1⟩]]
def turned : Fin 2 → Fin 2 → G := ![![1, ⟨0, 1⟩], ![1, ⟨0, -1⟩]]
def plain : Fin 2 → Fin 2 → G := ![![1, 0], ![0, 1]]
/-- **One quarter turn where they meet is enough:** 12/5 against 2. And nothing is lost in any of the four questions -/
theorem one_quarter_turn_is_enough : strength (table plain) (table slant) (table mirror) (table turned) (sums [turning (whereTheyMeet 1)] fun _ : Fin (2 * 2) => (1 : ℂ)) = 12 / 5 ∧
    NothingLost (pattern plain) ∧ NothingLost (pattern slant) ∧ NothingLost (pattern mirror) ∧ NothingLost (pattern turned) := by
  have w : ∀ i j : Fin 2, sums [turning (whereTheyMeet 1)] (fun _ : Fin (2 * 2) => (1 : ℂ)) (two i j) = 1 * num (if i = 1 ∧ j = 1 then ⟨0, 1⟩ else 1) := fun i j => by
    rw [turning_does]; unfold whereTheyMeet; by_cases e : i = 1 ∧ j = 1
    · rw [if_pos e, if_pos e]; simp [num]
    · rw [if_neg e, if_neg e]; simp [num]
  refine ⟨?_, pattern_loses_nothing (N := 1) (by norm_num) (by decide), pattern_loses_nothing (N := 10) (by norm_num) (by decide), pattern_loses_nothing (N := 2) (by norm_num) (by decide), pattern_loses_nothing (N := 2) (by norm_num) (by decide)⟩
  unfold strength
  rw [agree_table _ _ (fun i j => if i = 1 ∧ j = 1 then ⟨0, 1⟩ else 1) one_ne_zero w 4 8 (by decide) (by decide), agree_table _ _ (fun i j => if i = 1 ∧ j = 1 then ⟨0, 1⟩ else 1) one_ne_zero w 4 8 (by decide) (by decide),
    agree_table _ _ (fun i j => if i = 1 ∧ j = 1 then ⟨0, 1⟩ else 1) one_ne_zero w 56 80 (by decide) (by decide), agree_table _ _ (fun i j => if i = 1 ∧ j = 1 then ⟨0, 1⟩ else 1) one_ne_zero w (-56) 80 (by decide) (by decide)]
  norm_num

end Minimal.Stages.Own.Two.Share
#print axioms Minimal.Stages.Own.Two.Share.telling_does_not_help
#print axioms Minimal.Stages.Own.Two.Share.never_more_than_two
#print axioms Minimal.Stages.Own.Two.Share.turns_that_add
#print axioms Minimal.Stages.Own.Two.Share.one_inside_the_other
#print axioms Minimal.Stages.Own.Two.Share.kept_by_the_first
#print axioms Minimal.Stages.Own.Two.Share.kept_by_the_second
#print axioms Minimal.Stages.Own.Two.Share.at_most_one
#print axioms Minimal.Stages.Own.Two.Share.quarter_turns_where_they_meet
#print axioms Minimal.Stages.Own.Two.Share.shared_or_shown
#print axioms Minimal.Stages.Own.Two.Share.how_much_a_turn_gives
#print axioms Minimal.Stages.Own.Two.Share.a_meeting_on_opposite_sides
#print axioms Minimal.Stages.Own.Two.Share.taking_note_is_done
#print axioms Minimal.Stages.Own.Two.Share.taking_note_shares
#print axioms Minimal.Stages.Own.Two.Share.from_nothing_to_the_strong_agreement
#print axioms Minimal.Stages.Own.Two.Share.one_quarter_turn_is_enough
#print axioms Minimal.Stages.Own.Two.Share.fringes_go_and_come_back

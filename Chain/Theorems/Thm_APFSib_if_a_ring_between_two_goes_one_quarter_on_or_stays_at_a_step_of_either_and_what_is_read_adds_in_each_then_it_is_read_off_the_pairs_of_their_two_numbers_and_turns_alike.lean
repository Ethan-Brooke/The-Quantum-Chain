/-
name: APFSib_if_a_ring_between_two_goes_one_quarter_on_or_stays_at_a_step_of_either_and_what_is_read_adds_in_each_then_it_is_read_off_the_pairs_of_their_two_numbers_and_turns_alike
title: If a ring between two goes one quarter on or stays at a step of either, and what is read adds in each, then it is read off the pairs of their two numbers, and turns alike
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 put together (Closet sib/Research/P10_put_together_2026-12-23), 23 December 2026, 12:38, on the author's words to him of 12:26, "Ok, can we put this all together and then derive the missing pieces?"; research, carried
 under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. given_any_form, with_one, no_half_way, four_and_no_fifth: how a ring stands goes by how the two stand, and at a step of either it goes one quarter on or stays. Then there are four such rings: it goes with neither, with the one, with the
    other, or with both. Never forward for the one and back for the other.
 2. one_with_one, pairs_of_their_two_numbers, a_turn_of_either: if what is read adds in the family of each, the other left as it is, and a mark beside its reverse leaves nothing, only the ring that goes with both is left. So what is read is
    made of pairs of their two numbers, a turn of either is one and the same turn of it, and a turn of both is its reverse.
 3. nothing_tells_which_stepped, read_off_the_pairs, the_same_turn: the same for every way of reading the rings, in anything where twice a thing is nothing only if the thing is. and_every_one_of_them: and every such sum of pairs is read so.
 4. Controls. without_a_forward_ring: the mirror adds and cancels in each. given_an_output_it_counts_the_rounds: a ring given one output keeps count of the rounds. what_it_is_given: only the crossing of the two drives makes a ring go with
    both.
note: Three readings are asked. (A) One step of either is at most one step of a ring between them; record 248 is counted inside P10. (B) How such a ring stands goes by how the two stand, and not by the order or number of the steps. (C) The
 installed sentence on marks side by side is said of what two hold, for each with the other left as it is. None has been classed. That two at one place hold anything is not said. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ARingBetweenTwoWhatItIsGivenAndWhatIsReadOfTheFamilyOfEach
import Theorems.Thm_APFSib_what_adds_and_cancels_is_fixed_by_the_number_and_not_the_other_way_and_said_of_what_two_hold_for_each_with_the_other_held_fixed_it_gives_one_ring_count_and_the_pair
import Definitions.Def_APFSib_AFamilyOfMarksOfNoNamesItsNumberAndWhatAddsAndCancels

set_option autoImplicit false

namespace APFSib.PutTogether

open APFSib.Proposition APFSib.ThisIsAdditivity

/-- **1. Whatever form it is given, that is what it does.** -/
theorem given_any_form {f : Stand → Stand → Bool} {z : Stand → Stand → Stand} (h : Given f z) : Between z :=
  ⟨fun x y => by rw [h.one]; split <;> simp, fun x y => by rw [h.other]; split <;> simp⟩

/-- one ring beside one: it goes with it, or it stays -/
theorem with_one : ∀ g : Stand → Stand, (∀ x, g (knock x) = g x ∨ g (knock x) = knock (g x)) →
    (∀ x, num (g x) = num (g rest)) ∨ (∀ x, num (g x) = num (g rest) * num x) := by
  intro g h
  have a := h (false, false); have b := h (true, false); have c := h (true, true); have d := h (false, true)
  simp only [knock, Bool.not_false, Bool.not_true] at a b c d
  have key : ∀ p q r s : Stand, (q = p ∨ q = knock p) → (r = q ∨ r = knock q) → (s = r ∨ s = knock r) → (p = s ∨ p = knock s) →
      (num q = num p ∧ num r = num p ∧ num s = num p) ∨ (num q = num p * I ∧ num r = num p * -1 ∧ num s = num p * -I) := by decide
  rcases key _ _ _ _ a b c d with ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩
  · left; rintro ⟨p, q⟩; cases p <;> cases q <;> first | rfl | assumption
  · right; rintro ⟨p, q⟩; cases p <;> cases q
    · show _ = _ * (1 : GaussianInt); rw [mul_one]
    · exact e₃
    · exact e₁
    · exact e₂

/-- Whether it goes with the one is the same after a step of the other. -/
theorem no_half_way : ∀ p q r s : Stand, (r = p ∨ r = knock p) → (s = q ∨ s = knock q) →
    ¬ (num q = num p ∧ num s = num r * num (true, true)) ∧ ¬ (num q = num p * num (true, true) ∧ num s = num r) := by decide

/-- **2. Four rings there can be between two, and no fifth.** It goes with neither, with the one, with the other, or with both. Never back,
by (A): a step of either is never a step the other way round. -/
theorem four_and_no_fifth {z : Stand → Stand → Stand} (h : Between z) :
    (∀ x y, num (z x y) = num (z rest rest)) ∨ (∀ x y, num (z x y) = num (z rest rest) * num x) ∨
      (∀ x y, num (z x y) = num (z rest rest) * num y) ∨ (∀ x y, num (z x y) = num (z rest rest) * (num x * num y)) := by
  have row := fun y => with_one (fun x => z x y) fun x => h.one x y
  have col := with_one (fun y => z rest y) fun y => h.other rest y
  have stays : ∀ y, (∀ x, num (z x y) = num (z rest y)) → ∀ x, num (z x (knock y)) = num (z rest (knock y)) := fun y r => by
    rcases row (knock y) with q | q
    · exact q
    · exact absurd ⟨r (true, true), q (true, true)⟩ (no_half_way _ _ _ _ (h.other rest y) (h.other (true, true) y)).1
  have goes : ∀ y, (∀ x, num (z x y) = num (z rest y) * num x) → ∀ x, num (z x (knock y)) = num (z rest (knock y)) * num x := fun y r => by
    rcases row (knock y) with q | q
    · exact absurd ⟨r (true, true), q (true, true)⟩ (no_half_way _ _ _ _ (h.other rest y) (h.other (true, true) y)).2
    · exact q
  have round : ∀ P : Stand → Prop, P rest → (∀ y, P y → P (knock y)) → ∀ y, P y := by
    rintro P p k ⟨a, b⟩
    cases a <;> cases b
    · exact p
    · exact k _ (k _ (k _ p))
    · exact k _ p
    · exact k _ (k _ p)
  have same : (∀ y x, num (z x y) = num (z rest y)) ∨ (∀ y x, num (z x y) = num (z rest y) * num x) := by
    rcases row rest with r | r
    · exact Or.inl (round _ r stays)
    · exact Or.inr (round _ r goes)
  rcases same with s | s <;> rcases col with c | c
  · exact Or.inl fun x y => (s y x).trans (c y)
  · exact Or.inr (Or.inr (Or.inl fun x y => (s y x).trans (c y)))
  · exact Or.inr (Or.inl fun x y => by rw [s y x, c y])
  · exact Or.inr (Or.inr (Or.inr fun x y => by rw [s y x, c y]; ring))

variable {V₀ V₁ : Type} [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]

theorem one_and_its_reverse {W G : Type} [DecidableEq W] [AddCommGroup G] {F : Family W → G} (h : Adds F) (k : W) (x : Stand) :
    F {(k, x)} + F {(k, reverse x)} = 0 := by rw [← h.add]; exact h.nothing k x

theorem num_reverse : ∀ x : Stand, num (reverse x) = -num x := by decide

omit [Fintype V₀] [Fintype V₁] in
/-- **3. One with one: the ring that goes with both is all that is left.** The rings that go with neither, or with one alone, leave nothing. -/
theorem one_with_one (J : Family V₀ → Family V₁ → GaussianInt) (a : ReadsEach J) (r : OfRings J) (k : V₀) (l : V₁) :
    ∃ c, ∀ x y, J {(k, x)} {(l, y)} = c * (num x * num y) := by
  obtain ⟨n, w, z, hz, e⟩ := r k l
  -- what is read is: so much that goes with neither, with the one, with the other, with both
  have parts : ∀ m : Fin n, ∃ p q s t : GaussianInt, ∀ x y, w m * num (z m x y) = p + q * num x + s * num y + t * (num x * num y) := by
    intro m
    rcases four_and_no_fifth (hz m) with h | h | h | h
    · exact ⟨w m * num (z m rest rest), 0, 0, 0, fun x y => by rw [h]; ring⟩
    · exact ⟨0, w m * num (z m rest rest), 0, 0, fun x y => by rw [h]; ring⟩
    · exact ⟨0, 0, w m * num (z m rest rest), 0, fun x y => by rw [h]; ring⟩
    · exact ⟨0, 0, 0, w m * num (z m rest rest), fun x y => by rw [h]; ring⟩
  choose p q s t h using parts
  have whole : ∀ x y, J {(k, x)} {(l, y)} = ∑ m, p m + (∑ m, q m) * num x + (∑ m, s m) * num y + (∑ m, t m) * (num x * num y) := by
    intro x y
    rw [e, Finset.sum_congr rfl fun m _ => h m x y]
    simp only [Finset.sum_add_distrib, Finset.sum_mul]
  set P := ∑ m, p m; set Q := ∑ m, q m; set S := ∑ m, s m; set T := ∑ m, t m
  have two : (2 : GaussianInt) ≠ 0 := by decide
  have one := fun x y => one_and_its_reverse (a.one {(l, y)}) k x
  have oth := fun x y => one_and_its_reverse (a.other {(k, x)}) l y
  simp only [whole, num_reverse] at one oth
  have n₀ : num rest = 1 := rfl
  have n₂ : num (true, true) = -1 := rfl
  have a₁ := one rest rest; have a₂ := one rest (true, true); have b₁ := oth rest rest; have b₂ := oth (true, true) rest
  simp only [n₀, n₂] at a₁ a₂ b₁ b₂
  have P0 : P = 0 := mul_left_cancel₀ (mul_ne_zero two two) (by linear_combination a₁ + a₂)
  have S0 : S = 0 := mul_left_cancel₀ (mul_ne_zero two two) (by linear_combination a₁ - a₂)
  have Q0 : Q = 0 := mul_left_cancel₀ (mul_ne_zero two two) (by linear_combination b₁ - b₂)
  exact ⟨T, fun x y => by rw [whole, P0, Q0, S0]; ring⟩

theorem turned_once (x : Stand) : num (knock x) = I * num x := a_knock_is_a_quarter_turn x

/-- **4. P10's first sentence.** What is read of two occupants is made of the pairs of their two numbers, and nothing more. -/
theorem pairs_of_their_two_numbers (J : Family V₀ → Family V₁ → GaussianInt) (a : ReadsEach J) (r : OfRings J) :
    ∃ c : V₀ → V₁ → GaussianInt, ∀ s t, J s t = ∑ k, ∑ l, c k l * (number s k * number t l) := by
  choose c hc using fun k l => one_with_one J a r k l
  refine ⟨c, fun s t => ?_⟩
  have as_turns : ∀ m d : GaussianInt, m.re • d + m.im • (d * I) = m * d := by intro m d; ext <;> simp [I]
  have inner : ∀ k x, J {(k, x)} t = ∑ l, c k l * (num x * number t l) := by
    intro k x
    rw [read_off_the_number (J {(k, x)}) (a.other _) t]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hc, hc]
    have : c k l * (num x * num (true, false)) = (c k l * (num x * num (false, false))) * I := by
      show c k l * (num x * I) = c k l * (num x * 1) * I; ring
    rw [this, as_turns]; show _ * (c k l * (num x * 1)) = _; ring
  have e := read_off_the_number (fun s => J s t) (a.one t) s
  rw [show J s t = _ from e]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e₁ : J {(k, (true, false))} t = J {(k, (false, false))} t * I := by
    rw [inner, inner, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    show c k l * (I * _) = c k l * (1 * _) * I; ring
  show (number s k).re • J {(k, (false, false))} t + (number s k).im • J {(k, (true, false))} t = _
  rw [e₁, as_turns, inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  show _ * (c k l * (1 * _)) = _; ring

theorem its_number_turns {W : Type} [DecidableEq W] (s : Family W) (i : W) : number (stepped s) i = I * number s i := by
  induction s using Multiset.induction_on with
  | empty => simp [number, stepped]
  | cons m s ih =>
    rw [show stepped (m ::ₘ s) = (m.1, knock m.2) ::ₘ stepped s from Multiset.map_cons _ _ _, number_cons, number_cons, ih]
    by_cases h : m.1 = i <;> simp [h, turned_once, mul_add]

/-- **5. P10's second sentence.** A turn of either is one and the same turn of what is read of the two, the same way round, and a turn of both
is its reverse. -/
theorem a_turn_of_either (J : Family V₀ → Family V₁ → GaussianInt) (a : ReadsEach J) (r : OfRings J) (s : Family V₀) (t : Family V₁) :
    J (stepped s) t = I * J s t ∧ J s (stepped t) = I * J s t ∧ J (stepped s) (stepped t) = -J s t := by
  obtain ⟨c, h⟩ := pairs_of_their_two_numbers J a r
  have II : I * I = -1 := by decide
  simp only [h, its_number_turns, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine ⟨?_, ?_, ?_⟩ <;> refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  · ring
  · ring
  · linear_combination (c k l * (number s k * number t l)) * II

/-- **6. And every such thing is read of rings:** nothing on the list is left out. -/
theorem and_every_one_of_them (c : V₀ → V₁ → GaussianInt) :
    let J : Family V₀ → Family V₁ → GaussianInt := fun s t => ∑ k, ∑ l, c k l * (number s k * number t l)
    ReadsEach J ∧ OfRings J := by
  have num_add : ∀ {W : Type} [DecidableEq W] (s t : Family W) (i : W), number (s + t) i = number s i + number t i := by
    intro W _ s t i; simp [number]
  have num_rev : ∀ {W : Type} [DecidableEq W] (i j : W) (q : Stand), number ({(i, q)} + {(i, reverse q)} : Family W) j = 0 := by
    intro W _ i j q; rw [num_add]; by_cases h : i = j <;> simp [number, h, num_reverse]
  refine ⟨⟨fun t => ⟨fun s s' => ?_, fun i q => ?_⟩, fun s => ⟨fun t t' => ?_, fun i q => ?_⟩⟩, fun k l => ?_⟩
  · simp only [num_add, add_mul, mul_add, Finset.sum_add_distrib]
  · simp only [num_rev, zero_mul, mul_zero, Finset.sum_const_zero]
  · simp only [num_add, mul_add, Finset.sum_add_distrib]
  · simp only [num_rev, mul_zero, Finset.sum_const_zero]
  · obtain ⟨F, hF, -⟩ := the_rule_exists_and_is_one
    refine ⟨1, fun _ => c k l, fun _ => F, fun _ => ⟨fun x y => Or.inr (hF.one x y), fun x y => Or.inr (hF.other x y)⟩, fun x y => ?_⟩
    have one : ∀ {W : Type} [DecidableEq W] (i j : W) (q : Stand), number ({(i, q)} : Family W) j = if i = j then num q else 0 := by
      intro W _ i j q; simp [number]
    simp only [one, Finset.univ_unique, Finset.sum_singleton]
    rw [Finset.sum_eq_single k (fun b _ n => by simp [Ne.symm n]) (by simp), Finset.sum_eq_single l (fun b _ n => by simp [Ne.symm n]) (by simp)]
    simp only [if_true, the_number_for_both hF]

section however

variable {G : Type} [AddCommGroup G]

theorem num_tells : ∀ p q : Stand, num p = num q → p = q := by decide

omit [Fintype V₀] [Fintype V₁] in
/-- **7. Nothing tells which of the two stepped,** however the rings are read. -/
theorem nothing_tells_which_stepped (t₂ : ∀ g : G, g + g = 0 → g = 0) (J : Family V₀ → Family V₁ → G) (a : ReadsEach J) (h : OfRingsRead J)
    (k : V₀) (l : V₁) (x y : Stand) : J {(k, knock x)} {(l, y)} = J {(k, x)} {(l, knock y)} := by
  obtain ⟨n, φ, z, hz, e⟩ := h k l
  let D : Stand → Stand → G := fun x y => J {(k, knock x)} {(l, y)} - J {(k, x)} {(l, knock y)}
  have four : D x y - D (reverse x) y - D x (reverse y) + D (reverse x) (reverse y) = 0 := by
    have d : ∀ x y, D x y = ∑ r, (φ r (z r (knock x) y) - φ r (z r x (knock y))) := by
      intro x y; show J _ _ - J _ _ = _; rw [e, e, ← Finset.sum_sub_distrib]
    rw [d, d, d, d, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r _ => ?_
    rcases four_and_no_fifth (hz r) with q | q | q | q
    · have c : ∀ x y, z r x y = z r rest rest := fun x y => num_tells _ _ (q x y)
      simp only [c]; abel
    · have c : ∀ x y, z r x y = z r x rest := fun x y => num_tells _ _ ((q x y).trans (q x rest).symm)
      rw [c (knock x) y, c x (knock y), c (knock (reverse x)) y, c (reverse x) (knock y), c (knock x) (reverse y), c x (knock (reverse y)),
        c (knock (reverse x)) (reverse y), c (reverse x) (knock (reverse y))]; abel
    · have c : ∀ x y, z r x y = z r rest y := fun x y => num_tells _ _ ((q x y).trans (q rest y).symm)
      rw [c (knock x) y, c x (knock y), c (knock (reverse x)) y, c (reverse x) (knock y), c (knock x) (reverse y), c x (knock (reverse y)),
        c (knock (reverse x)) (reverse y), c (reverse x) (knock (reverse y))]; abel
    · have c : ∀ x y, z r (knock x) y = z r x (knock y) := fun x y => num_tells _ _ (by rw [q (knock x) y, q x (knock y), turned_once x, turned_once y]; ring)
      simp only [c]; abel
  have o₁ : ∀ x y, J {(k, reverse x)} {(l, y)} = -J {(k, x)} {(l, y)} := fun x y =>
    (neg_eq_of_add_eq_zero_right (one_and_its_reverse (a.one {(l, y)}) k x)).symm
  have o₂ : ∀ x y, J {(k, x)} {(l, reverse y)} = -J {(k, x)} {(l, y)} := fun x y =>
    (neg_eq_of_add_eq_zero_right (one_and_its_reverse (a.other {(k, x)}) l y)).symm
  have kr : ∀ x : Stand, knock (reverse x) = reverse (knock x) := by decide
  have D₁ : ∀ x y, D (reverse x) y = -D x y := fun x y => by
    show J _ _ - J _ _ = -(J _ _ - J _ _); rw [kr, o₁, o₁]; abel
  have D₂ : ∀ x y, D x (reverse y) = -D x y := fun x y => by
    show J _ _ - J _ _ = -(J _ _ - J _ _); rw [kr, o₂, o₂]; abel
  rw [D₁, D₂, D₁, D₂] at four
  exact sub_eq_zero.mp (t₂ _ (t₂ _ (by rw [← four]; show D x y + D x y + (D x y + D x y) = _; abel)))

/-- **8. P10 whole, however the rings are read.** What is read of the two is read off the pairs of their two numbers, and nothing more. -/
theorem read_off_the_pairs (t₂ : ∀ g : G, g + g = 0 → g = 0) (J : Family V₀ → Family V₁ → G) (a : ReadsEach J) (h : OfRingsRead J)
    (s : Family V₀) (t : Family V₁) : J s t = ∑ k, ∑ l, ((number s k * number t l).re • J {(k, rest)} {(l, rest)} +
      (number s k * number t l).im • J {(k, (true, false))} {(l, rest)}) := by
  have sh := nothing_tells_which_stepped t₂ J a h
  have e := read_off_the_number (fun s => J s t) (a.one t) s
  rw [show J s t = _ from e]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e₀ := read_off_the_number (J {(k, (false, false))}) (a.other _) t
  have e₁ := read_off_the_number (J {(k, (true, false))}) (a.other _) t
  show (number s k).re • J {(k, (false, false))} t + (number s k).im • J {(k, (true, false))} t = _
  rw [e₀, e₁, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have c₁ : J {(k, (false, false))} {(l, (true, false))} = J {(k, (true, false))} {(l, rest)} := (sh k l rest rest).symm
  have c₂ : J {(k, (true, false))} {(l, (true, false))} = -J {(k, rest)} {(l, rest)} :=
    (sh k l (true, false) rest).symm.trans (neg_eq_of_add_eq_zero_right (one_and_its_reverse (a.one {(l, rest)}) k rest)).symm
  rw [c₁, c₂]
  show (number s k).re • ((number t l).re • J {(k, rest)} {(l, rest)} + _) + (number s k).im • ((number t l).re • _ + _) = _
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
  module

/-- **9. A turn of either is the same turn,** however the rings are read, and a turn of both is the reverse. -/
theorem the_same_turn (t₂ : ∀ g : G, g + g = 0 → g = 0) (J : Family V₀ → Family V₁ → G) (a : ReadsEach J) (h : OfRingsRead J)
    (s : Family V₀) (t : Family V₁) : J (stepped s) t = J s (stepped t) ∧ J (stepped s) (stepped t) = -J s t := by
  have e := read_off_the_pairs t₂ J a h
  constructor
  · rw [e, e]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [its_number_turns, its_number_turns, show I * number s k * number t l = number s k * (I * number t l) by ring]
  · rw [e, e, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have II : I * I = -1 := by decide
    rw [its_number_turns, its_number_turns, show I * number s k * (I * number t l) = -(number s k * number t l) by
      linear_combination (number s k * number t l) * II, Zsqrtd.re_neg, Zsqrtd.im_neg]
    module

end however

/-- **Let the ring have a step back, and the mirror comes in.** It reads each family alike, and a turn of the other is a turn the other way. -/
theorem without_a_forward_ring : let M : Family Unit → Family Unit → GaussianInt := fun s t => number s () * star (number t ())
    ReadsEach M ∧ (∀ s t, M (stepped s) t = I * M s t ∧ M s (stepped t) = -(I * M s t)) ∧ ¬ OfRings M := by
  intro M
  have num_add : ∀ s t : Family Unit, number (s + t) () = number s () + number t () := by intro s t; simp [number]
  have num_rev : ∀ q : Stand, number ({((), q)} + {((), reverse q)} : Family Unit) () = 0 := by
    intro q; rw [num_add]; simp [number, num_reverse]
  have sI : star I = -I := by decide
  have reads : ReadsEach M := by
    refine ⟨fun t => ⟨fun s s' => ?_, fun i q => ?_⟩, fun s => ⟨fun t t' => ?_, fun i q => ?_⟩⟩
    · show number (s + s') () * _ = _; rw [num_add, add_mul]
    · show number _ () * _ = _; rw [num_rev, zero_mul]
    · show _ * star (number (t + t') ()) = _; rw [num_add, star_add, mul_add]
    · show _ * star (number _ ()) = _; rw [num_rev, star_zero, mul_zero]
  have turns : ∀ s t, M (stepped s) t = I * M s t ∧ M s (stepped t) = -(I * M s t) := by
    intro s t
    constructor
    · show number (stepped s) () * _ = I * (_ * _); rw [its_number_turns, mul_assoc]
    · show _ * star (number (stepped t) ()) = -(I * (_ * star _)); rw [its_number_turns, star_mul, sI]; ring
  refine ⟨reads, turns, fun r => ?_⟩
  have h := (a_turn_of_either M reads r {((), rest)} {((), rest)}).2.1
  rw [(turns _ _).2] at h
  revert h
  show ¬ -(I * (number _ () * star (number _ ()))) = I * (number _ () * star (number _ ()))
  simp only [number, Multiset.map_singleton, Multiset.sum_singleton, if_true]
  decide

/-- **A ring that is given the one's first output** keeps count of the rounds: no way of standing goes by how the one stands. So how it
stands is a record of steps taken. -/
theorem given_an_output_it_counts_the_rounds : ¬ ∃ g : Stand → Stand, ∀ x, g (knock x) = if (knock x).1 = x.1 then g x else knock (g x) := by
  rintro ⟨g, h⟩
  have a : g (true, false) = knock (g (false, false)) := (h (false, false)).trans (if_neg (by decide))
  have b : g (true, true) = g (true, false) := (h (true, false)).trans (if_pos rfl)
  have c : g (false, true) = knock (g (true, true)) := (h (true, true)).trans (if_neg (by decide))
  have d : g (false, false) = g (false, true) := (h (false, true)).trans (if_pos rfl)
  have : ∀ p q r s : Stand, q = knock p → r = q → s = knock r → p = s → False := by decide
  exact this _ _ _ _ a b c d

/-- **A ring that goes with both is given the crossing of the one's drive by the other's,** and nothing else will do: whichever of them is
crossed, it is crossed. -/
theorem what_it_is_given {f : Stand → Stand → Bool} (c : ∀ x y, f (knock x) y ≠ f x y) (d : ∀ x y, f x (knock y) ≠ f x y) (x y : Stand) :
    f x y = (f rest rest ^^ ((x.1 ^^ x.2) ^^ (y.1 ^^ y.2))) := by
  have g : ∀ g : Stand → Bool, (∀ x, g (knock x) ≠ g x) → ∀ x, g x = (g rest ^^ (x.1 ^^ x.2)) := by decide
  rw [g (fun x => f x y) (fun x => c x y) x, g (fun y => f rest y) (fun y => d rest y) y]
  cases f rest rest <;> cases (x.1 ^^ x.2) <;> cases (y.1 ^^ y.2) <;> rfl

end APFSib.PutTogether

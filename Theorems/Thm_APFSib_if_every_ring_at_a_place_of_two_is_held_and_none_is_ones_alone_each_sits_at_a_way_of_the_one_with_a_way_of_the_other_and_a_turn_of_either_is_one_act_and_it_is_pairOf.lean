/-
name: APFSib_if_every_ring_at_a_place_of_two_is_held_and_none_is_ones_alone_each_sits_at_a_way_of_the_one_with_a_way_of_the_other_and_a_turn_of_either_is_one_act_and_it_is_pairOf
title: If every ring at a place of two is held and none is one's alone, each sits at a way of the one with a way of the other, and a turn of either is one act, and it is pairOf
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from "both are there", Closet c4acdf87d, 23 December 2026, on the author's words to him of 10:05 to 10:14; research, carried under record 196. Definitions are placed apart from theorems. No
 statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. both_there_exactly, each_ring_sits_at_a_pair, a_step_of_either, a_turn_of_either, nothing_more: both are there on every ring exactly when every ring is held and none is one's alone, and then the rest.
 2. it_is_a_sum_of_pairs, it_is_the_pair, it_is_pairOf, P10_from_both_there: what is read is a sum of pairs; a rule that adds, turns so and starts so is the product; at two headings it is the tree's `pairOf`.
 3. exactly: of held rings, "none is one's alone" says exactly that a step of either is one act.
 4. with_no_owner, the_difference_says_who: the same with no owner named, where no ring says who stepped. The ring of the difference is there to be had, and it says who.
 5. side_by_side_only_one_is_there, there_is_such_a_place: a control, and that the premises can be met.
note: That each ring at a place is a way of everything that is there is a premise, as strong as P10's second sentence. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_APlaceOfTwoWhoseRingsAreAtAWayOfEachOrOfNone
import Theorems.Thm_APFSib_a_ring_at_a_place_of_two_that_speaks_of_no_one_alone_is_everybodys_or_nobodys_and_everybodys_reads_the_sum_and_the_difference_is_never_among_them
import Definitions.Def_APFSib_WhereARingIsAfterTheStepsOfTwoByWhoseOwnItIs

set_option autoImplicit false

namespace APFSib.WhoseRing

open APFSib.Everybodys

variable {m n : ℕ} {Ring : Type}

/-- **0. "Both are there" is the two things asked, and no more:** every ring is held, and none is one's alone. -/
theorem both_there_exactly (P : Place m n Ring) : P.BothThere ↔ P.Held ∧ P.NoOnesAlone := by
  constructor
  · intro b
    have one : (1 : ZMod 4) ≠ 0 := by decide
    exact ⟨fun r => ⟨1, 0, by simp [after, (b r).1, one]⟩,
      fun r => (of_no_one_alone_is_everybodys_or_nobodys _ _).2 ((b r).1.trans (b r).2.symm)⟩
  · rintro ⟨h, o⟩ r
    exact held_it_is_everybodys _ _ (o r) (h r)

/-- **1. Every ring there is everybody's, and it sits at a way of the one with a way of the other.** The pairs of ways come out;
they were not put in. -/
theorem each_ring_sits_at_a_pair (P : Place m n Ring) (h : P.Held) (o : P.NoOnesAlone) (r : Ring) :
    ∃ i j, P.first r = some i ∧ P.second r = some j := by
  obtain ⟨a, b⟩ := held_it_is_everybodys _ _ (o r) (h r)
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 a
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 b
  exact ⟨i, j, hi, hj⟩

/-- **2. A step of either is one and the same act:** one step of every ring there. -/
theorem a_step_of_either (P : Place m n Ring) (h : P.Held) (o : P.NoOnesAlone) (v : Ring → ZMod 4) :
    P.step₁ v = (fun r => v r + 1) ∧ P.step₂ v = fun r => v r + 1 := by
  constructor <;> funext r <;> obtain ⟨a, b⟩ := held_it_is_everybodys _ _ (o r) (h r) <;> simp [Place.step₁, Place.step₂, after, a, b]

theorem one_step_is_a_quarter_turn (k : ZMod 4) : num (k + 1) = ⟨0, 1⟩ * num k := by
  revert k; decide

/-- **3. So a turn of either is the one quarter turn of what they hold, the same way round.** This is P10's second sentence. -/
theorem a_turn_of_either [Fintype Ring] (P : Place m n Ring) (h : P.Held) (o : P.NoOnesAlone) (v : Ring → ZMod 4) (i : Fin m) (j : Fin n) :
    reads P (P.step₁ v) i j = ⟨0, 1⟩ * reads P v i j ∧ reads P (P.step₂ v) i j = ⟨0, 1⟩ * reads P v i j := by
  obtain ⟨a, b⟩ := a_step_of_either P h o v
  have go : reads P (fun r => v r + 1) i j = ⟨0, 1⟩ * reads P v i j := by
    unfold reads
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split
    · exact one_step_is_a_quarter_turn _
    · rw [mul_zero]
  rw [a, b]; exact ⟨go, go⟩

/-- **4. And nothing is left out of the reading:** every ring there is read, at exactly one pair of ways. -/
theorem nothing_more (P : Place m n Ring) (h : P.Held) (o : P.NoOnesAlone) (r : Ring) :
    ∃! p : Fin m × Fin n, P.first r = some p.1 ∧ P.second r = some p.2 := by
  obtain ⟨i, j, hi, hj⟩ := each_ring_sits_at_a_pair P h o r
  refine ⟨(i, j), ⟨hi, hj⟩, fun q hq => ?_⟩
  exact Prod.ext (Option.some.inj (hq.1.symm.trans hi)) (Option.some.inj (hq.2.symm.trans hj))

/-- **5. Pairs, and sums of pairs.** Whatever is read at the pairs of ways is a sum of pairs `x i * y j`. -/
theorem it_is_a_sum_of_pairs (N : Fin m → Fin n → GaussianInt) :
    ∃ (x : Fin m → Fin m → GaussianInt) (y : Fin m → Fin n → GaussianInt), ∀ i j, N i j = ∑ k, x k i * y k j := by
  refine ⟨fun k i => if k = i then 1 else 0, N, fun i j => ?_⟩
  simp

/-- **6. The exact fit.** Of rings that are held, "no ring is one's alone" says just what P10's second sentence says: a step of either
leaves the same. -/
theorem exactly (P : Place m n Ring) (h : P.Held) : P.NoOnesAlone ↔ ∀ v, P.step₁ v = P.step₂ v := by
  constructor
  · intro o v; obtain ⟨a, b⟩ := a_step_of_either P h o v; rw [a, b]
  · intro e r
    refine (of_no_one_alone_is_everybodys_or_nobodys _ _).2 ?_
    have := congrFun (e fun _ => 0) r
    have one : (1 : ZMod 4) ≠ 0 := by decide
    revert this
    unfold Place.step₁ Place.step₂
    cases (P.first r).isSome <;> cases (P.second r).isSome <;> simp [after, one, one.symm]

theorem as_turns (c : GaussianInt) : c = (c.re : GaussianInt) + (c.im : GaussianInt) * I := by
  ext <;> simp [I]

/-- **7. The number at a pair of ways is the product of the two numbers.** Take any rule that gives, for what the one holds and what the
other holds, what is read at each pair of ways. Let it add in each (oriented multiplicity), let a turn of either be the one quarter
turn of it (3, above), and let the one at way `k` with the other at way `l`, neither turned, be one ring at that pair. Then it is the pair. -/
theorem it_is_the_pair (f : (Fin m → GaussianInt) →+ (Fin n → GaussianInt) →+ (Fin m → Fin n → GaussianInt))
    (turn₁ : ∀ x y, f (fun i => I * x i) y = fun i j => I * f x y i j) (turn₂ : ∀ x y, f x (fun j => I * y j) = fun i j => I * f x y i j)
    (one : ∀ k l, f (Pi.single k 1) (Pi.single l 1) = Pi.single k (Pi.single l 1)) (x : Fin m → GaussianInt) (y : Fin n → GaussianInt)
    (i : Fin m) (j : Fin n) : f x y i j = x i * y j := by
  have int₁ : ∀ (a : ℤ) x y, f (fun i => (a : GaussianInt) * x i) y = fun i j => (a : GaussianInt) * f x y i j := by
    intro a x y
    have e : (fun i => (a : GaussianInt) * x i) = a • x := by funext i; simp
    rw [e, map_zsmul]; funext i j; simp
  have int₂ : ∀ (a : ℤ) x y, f x (fun j => (a : GaussianInt) * y j) = fun i j => (a : GaussianInt) * f x y i j := by
    intro a x y
    have e : (fun i => (a : GaussianInt) * y i) = a • y := by funext i; simp
    rw [e, map_zsmul]; funext i j; simp
  have lin₁ : ∀ (c : GaussianInt) x y, f (fun i => c * x i) y = fun i j => c * f x y i j := by
    intro c x y
    have e : (fun i => c * x i) = (fun i => (c.re : GaussianInt) * x i) + fun i => (c.im : GaussianInt) * (I * x i) := by
      funext i; simp only [Pi.add_apply]; linear_combination x i * as_turns c
    rw [e, map_add, AddMonoidHom.add_apply, int₁, int₁, turn₁]
    funext i j; simp only [Pi.add_apply]; linear_combination (-(f x y i j)) * as_turns c
  have lin₂ : ∀ (c : GaussianInt) x y, f x (fun j => c * y j) = fun i j => c * f x y i j := by
    intro c x y
    have e : (fun i => c * y i) = (fun i => (c.re : GaussianInt) * y i) + fun i => (c.im : GaussianInt) * (I * y i) := by
      funext i; simp only [Pi.add_apply]; linear_combination y i * as_turns c
    rw [e, map_add, int₂, int₂, turn₂]
    funext i j; simp only [Pi.add_apply]; linear_combination (-(f x y i j)) * as_turns c
  have sx : x = ∑ k, fun i => x k * (Pi.single k 1 : Fin m → GaussianInt) i := by
    funext i; rw [Finset.sum_apply]; simp [Pi.single_apply]
  have sy : y = ∑ l, fun j => y l * (Pi.single l 1 : Fin n → GaussianInt) j := by
    funext j; rw [Finset.sum_apply]; simp [Pi.single_apply]
  have key : f x y = ∑ k, ∑ l, fun i j => x k * (y l * (Pi.single k (Pi.single l 1) : Fin m → Fin n → GaussianInt) i j) := by
    have s₁ : f x y = ∑ k, fun i j => x k * f (Pi.single k 1) y i j := by
      conv_lhs => rw [sx]
      rw [map_sum, AddMonoidHom.finsetSum_apply]
      exact Finset.sum_congr rfl fun k _ => lin₁ _ _ _
    have s₂ : ∀ k, f (Pi.single k 1) y = ∑ l, fun i j => y l * (Pi.single k (Pi.single l 1) : Fin m → Fin n → GaussianInt) i j := by
      intro k
      conv_lhs => rw [sy]
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [lin₂, one]
    rw [s₁]
    refine Finset.sum_congr rfl fun k _ => ?_
    funext i j
    rw [s₂ k]
    simp only [Finset.sum_apply, Finset.mul_sum]
  rw [key]
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single i (fun k _ e => Finset.sum_eq_zero fun l _ => by simp [Ne.symm e]) (by simp),
    Finset.sum_eq_single j (fun l _ e => by simp [Ne.symm e]) (by simp)]
  simp

open APFPaper6.TurnRule3 (Num4)

open APFPaper6.TwoWays (Joint2 pairOf jquarter)

/-- **8. The tree's `pairOf` is that pair, and its quarter turn is that turn.** -/
theorem it_is_pairOf (a b : Num4) (J : Joint2) (i j : Fin 2) :
    four (pairOf a b) i j = two a i * two b j ∧ four (jquarter J) i j = I * four J i j := by
  constructor <;> fin_cases i <;> fin_cases j <;> ext <;>
    simp [four, two, pairOf, APFPaper6.TwoWays.cmul, jquarter, APFPaper6.TwoWays.quarter, I] <;> ring

/-- **9. P10, both sentences.** At one place, let every ring be a way of everything there, and let two be there. Then
* each ring sits at a way of the one with a way of the other, and is read there and nowhere else;
* what is read is a sum of pairs;
* a turn of either is one and the same act, and it is the one quarter turn of what they hold, the same way round. -/
theorem P10_from_both_there [Fintype Ring] (P : Place m n Ring) (b : P.BothThere) (v : Ring → ZMod 4) :
    (∀ r, ∃! p : Fin m × Fin n, P.first r = some p.1 ∧ P.second r = some p.2) ∧
    (∃ (x : Fin m → Fin m → GaussianInt) (y : Fin m → Fin n → GaussianInt), ∀ i j, reads P v i j = ∑ k, x k i * y k j) ∧
    P.step₁ v = P.step₂ v ∧
    (∀ i j, reads P (P.step₁ v) i j = I * reads P v i j) ∧ ∀ i j, reads P (P.step₂ v) i j = I * reads P v i j := by
  obtain ⟨h, o⟩ := (both_there_exactly P).1 b
  exact ⟨nothing_more P h o, it_is_a_sum_of_pairs _, (exactly P h).1 o v, fun i j => (a_turn_of_either P h o v i j).1,
    fun i j => (a_turn_of_either P h o v i j).2⟩

/-- **10. P10's second sentence with no owner named.** Let no ring say who stepped, let each take its one step or stay, and let each be
held. Then a turn of either is the one quarter turn of what they hold. -/
theorem with_no_owner [Fintype Ring] (P : Moving m n Ring) (who : ∀ r, P.s r = P.t r) (step : ∀ r, P.s r = 0 ∨ P.s r = 1)
    (held : ∀ r, P.s r ≠ 0 ∨ P.t r ≠ 0) (v : Ring → ZMod 4) (i : Fin m) (j : Fin n) :
    P.reads (fun r => v r + P.s r) i j = I * P.reads v i j ∧ P.reads (fun r => v r + P.t r) i j = I * P.reads v i j := by
  have one : ∀ r, P.s r = 1 := fun r => (step r).resolve_left fun e => by
    rcases held r with h | h
    · exact h e
    · exact h ((who r).symm.trans e)
  have go : ∀ q : Ring → ZMod 4, (∀ r, q r = 1) → P.reads (fun r => v r + q r) i j = I * P.reads v i j := by
    intro q h
    unfold Moving.reads
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split
    · beta_reduce; rw [h]; exact one_step_is_a_quarter_turn _
    · rw [mul_zero]
  exact ⟨go _ one, go _ fun r => (who r).symm.trans (one r)⟩

theorem one_ne : (1 : ZMod 4) ≠ 0 := by decide

/-- **11. The ring of the difference is there to be had,** and it says who stepped. -/
theorem the_difference_says_who : ∃ P : Moving 1 1 Unit, (∀ r, P.s r ≠ 0) ∧ (∀ r, P.t r ≠ 0) ∧ ¬ ∀ r, P.s r = P.t r :=
  ⟨⟨fun _ => (0, 0), fun _ => 1, fun _ => 3⟩, fun _ => one_ne, fun _ => by show (3 : ZMod 4) ≠ 0; decide, fun h => absurd (show (1 : ZMod 4) = 3 from h ()) (by decide)⟩

theorem side_by_side_only_one_is_there (i : Fin m) :
    (sideBySide m n).Held ∧ ¬ (sideBySide m n).BothThere ∧ ¬ ∀ v, (sideBySide m n).step₁ v = (sideBySide m n).step₂ v := by
  have h : (sideBySide m n).Held := by
    rintro (r | r)
    · exact ⟨1, 0, by simp [sideBySide, after, one_ne]⟩
    · exact ⟨0, 1, by simp [sideBySide, after, one_ne]⟩
  have k : ¬ (sideBySide m n).BothThere := fun b => by simpa [sideBySide] using (b (Sum.inl i)).2
  exact ⟨h, k, fun e => k ((both_there_exactly _).2 ⟨h, (exactly _ h).2 e⟩)⟩

/-- **There is such a place:** a ring at each way of the one with each way of the other. -/
theorem there_is_such_a_place : ∃ P : Place m n (Fin m × Fin n), P.BothThere :=
  ⟨⟨fun p => some p.1, fun p => some p.2⟩, fun _ => ⟨rfl, rfl⟩⟩

end APFSib.WhoseRing

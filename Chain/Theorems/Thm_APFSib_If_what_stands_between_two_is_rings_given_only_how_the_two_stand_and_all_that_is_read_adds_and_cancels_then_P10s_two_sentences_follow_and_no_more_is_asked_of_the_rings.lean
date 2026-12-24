/-
name: APFSib_If_what_stands_between_two_is_rings_given_only_how_the_two_stand_and_all_that_is_read_adds_and_cancels_then_P10s_two_sentences_follow_and_no_more_is_asked_of_the_rings
title: If what stands between two is rings given only how the two stand, and all that is read adds and cancels, then P10s two sentences follow, and no more is asked of the rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from one sentence (Closet sib/Research/P10_from_one_sentence_2026-12-23), 23 December 2026, 13:32, message 671; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. at_most_one_step: the ring of eight marks, given a form of how the two stand, goes one quarter on or rests.
 2. read_one_by_one, round_first, those_that_come_round, B_comes_out: go round first and then on, and add.
 3. P10_from_one_sentence, and_every_one: the pairs of the two numbers, a turn of either the same turn, and every such reading is there.
 4. without_C_between, without_C_of_the_two: each part of the sentence is needed.
 5. all_the_fives, five_rings_hold_the_mirror: five rings that go by one another hold the mirror, though each takes one step at most.
note: Two readings are asked, and the Auditor has not classed them yet. (A) What stands between two is rings, each given how the two stand and nothing else that moves. (C) The installed sentence on oriented multiplicity is said of all three
 families, the rings between among them. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_RingsOfEightMarksBetweenTwoOverEveryRunOfSteps
import Theorems.Thm_APFAuditor_If_rings_may_be_read_alike_when_turned_right_over_or_read_two_at_a_time_the_mirror_comes_in_though_every_total_agrees
import Definitions.Def_APFAuditor_ARingThatFollowsAnyInputOfThePairAndTheMirrorAsATable

set_option autoImplicit false

namespace APFSib.OneSentence

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFAuditor.Paths300 APFCalculus LawsOfForm

/-- **1. So one step of either is at most one step of it, one way round,** and which side it is given shows in how it stands. -/
theorem at_most_one_step {f : Pair → Bool} {r : Hist → Marks} (h : Fed f r) : Direct fun p => outs (r p) := by
  constructor
  · intro b p
    show outs (r (b :: p)) = _ ∨ outs (r (b :: p)) = _
    rw [h.step]
    split
    · exact Or.inl rfl
    · exact Or.inr (one_way_round _ _ (h.settled p)).2
  · intro p q e
    have a := (read_off _ _ (h.settled p)).1
    have b := (read_off _ _ (h.settled q)).1
    rw [e, b] at a
    show (r p 2 ^^ r p 6) = (r q 2 ^^ r q 6)
    revert a; cases (r p 2 ^^ r p 6) <;> cases (r q 2 ^^ r q 6) <;> simp

variable {G : Type} [AddCommGroup G]

theorem read_one_by_one {n : ℕ} (F : Family (Fin n) → G) (a : Adds F) (r : Fin n → Hist → Marks) (h : Hist) :
    F (bank r h) = ∑ i, F {(i, outs (r i h))} := by
  have zero : F 0 = 0 := by have := a.add 0 0; rw [add_zero] at this; exact left_eq_add.1 this
  exact map_sum (⟨⟨F, zero⟩, a.add⟩ : Family (Fin n) →+ G) _ _

section trimming

variable {n : ℕ} (φ : Fin n → Stand → G) (z : Fin n → Hist → Stand)

/-- **2. Go round first, then go on, and add the two.** Every ring that the round has turned over cancels itself; every other counts twice. -/
theorem round_first (odd : ∀ i q, φ i (reverse q) = -φ i q) (d : ∀ i, Direct (z i)) (S : Finset (Fin n)) (p : Hist)
    (hp : pos p = (rest, rest)) (h : Hist) : ∑ i ∈ S, φ i (z i h) + ∑ i ∈ S, φ i (z i (h ++ p)) =
      ∑ i ∈ S.filter (fun i => z i p = z i []), φ i (z i h) + ∑ i ∈ S.filter (fun i => z i p = z i []), φ i (z i h) := by
  rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have t := transport (d i) p [] hp h
  rw [List.append_nil] at t
  rw [t]
  by_cases c : z i p = z i []
  · simp only [if_pos c]
  · simp only [if_neg c, odd]; abel

/-- **3. So the rings that come round the same are enough.** -/
theorem those_that_come_round (t₂ : ∀ g : G, g + g = 0 → g = 0) (odd : ∀ i q, φ i (reverse q) = -φ i q) (d : ∀ i, Direct (z i))
    (T : Pair → G) (S : Finset (Fin n)) (e : ∀ h, ∑ i ∈ S, φ i (z i h) = T (pos h)) :
    ∃ S' : Finset (Fin n), (∀ i ∈ S', Stable (z i)) ∧ ∀ h, ∑ i ∈ S', φ i (z i h) = T (pos h) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases good : ∀ i ∈ S, Stable (z i)
    · exact ⟨S, good, e⟩
    push Not at good
    obtain ⟨i, hi, unstable⟩ := good
    unfold Stable at unstable
    push Not at unstable
    obtain ⟨p, hp, ne⟩ := unstable
    refine ih (S.filter fun j => z j p = z j []) ⟨Finset.filter_subset _ _, fun h => ne (Finset.mem_filter.mp (h hi)).2⟩ fun h => ?_
    have a := round_first φ z odd d S p hp h
    rw [e, e, appendPos, hp] at a
    change T (pos h) + T (pos h) = _ at a
    refine sub_eq_zero.mp (t₂ _ ?_)
    rw [show ∀ u v : G, u - v + (u - v) = (u + u) - (v + v) from fun u v => by abel, ← a, sub_self]

end trimming

variable {V₀ V₁ : Type} [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]

omit [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁] in
/-- **4. Then it is read of rings that go by how the two stand.** What B asked for comes out. -/
theorem B_comes_out (t₂ : ∀ g : G, g + g = 0 → g = 0) (J : Family V₀ → Family V₁ → G) (h : OfWhatStandsBetween J) : OfRingsRead J := by
  intro k l
  obtain ⟨n, f, r, F, fed, a, e⟩ := h k l
  have odd : ∀ i q, F {(i, reverse q)} = -F {(i, q)} := fun i q => (neg_eq_of_add_eq_zero_right (one_and_its_reverse a i q)).symm
  obtain ⟨S, g, t⟩ := those_that_come_round (fun i q => F {(i, q)}) (fun i p => outs (r i p)) t₂ odd (fun i => at_most_one_step (fed i))
    (fun v => J {(k, v.1)} {(l, v.2)}) Finset.univ fun h => (read_one_by_one F a r h).symm.trans (e h)
  refine ⟨n, fun i q => if i ∈ S then F {(i, q)} else 0, fun i => if i ∈ S then chart (fun p => outs (r i p)) else fun _ _ => rest,
    fun i => ?_, fun x y => ?_⟩
  · dsimp only
    by_cases m : i ∈ S
    · rw [if_pos m]; exact between (at_most_one_step (fed i)) (g i m)
    · rw [if_neg m]; exact ⟨fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl⟩
  · have eq := t (go (x, y))
    rw [reach] at eq
    refine eq.symm.trans ?_
    symm
    refine (Finset.sum_subset (Finset.subset_univ S) (by intro i _ m; simp [m])).symm.trans (Finset.sum_congr rfl fun i hi => ?_)
    simp only [if_pos hi]; rfl

/-- **5. P10, from A and from one sentence said of all that is there.** What is read of the two is read off the pairs of their two numbers and
nothing more; a turn of either is the same turn; a turn of both is the reverse. -/
theorem P10_from_one_sentence (t₂ : ∀ g : G, g + g = 0 → g = 0) (J : Family V₀ → Family V₁ → G) (C : ReadsEach J) (AC : OfWhatStandsBetween J) :
    (∀ s t, J s t = ∑ k, ∑ l, ((number s k * number t l).re • J {(k, rest)} {(l, rest)} +
      (number s k * number t l).im • J {(k, (true, false))} {(l, rest)})) ∧
    ∀ s t, J (stepped s) t = J s (stepped t) ∧ J (stepped s) (stepped t) = -J s t :=
  ⟨read_off_the_pairs t₂ J C (B_comes_out t₂ J AC), the_same_turn t₂ J C (B_comes_out t₂ J AC)⟩

/-- **6. And every such thing is there to be read:** one ring for each pair, given the one's drive crossed by the other's. -/
theorem and_every_one (c : V₀ → V₁ → GaussianInt) :
    let J : Family V₀ → Family V₁ → GaussianInt := fun s t => ∑ k, ∑ l, c k l * (number s k * number t l)
    ReadsEach J ∧ OfWhatStandsBetween J := by
  refine ⟨(and_every_one_of_them c).1, fun k l => ?_⟩
  obtain ⟨⟨st, o₁, o₂⟩, g⟩ := there_is_one
  refine ⟨1, fun _ v => !((v.1.1 ^^ v.1.2) ^^ (v.2.1 ^^ v.2.2)), fun _ h => restAt (on (pos h).1 (pos h).2), fun s => c k l * number s 0,
    fun _ => ⟨fun h => st _ _, fun b h => ?_⟩, ⟨fun s t => ?_, fun i q => ?_⟩, fun h => ?_⟩
  · cases b
    · exact o₂ _ _
    · exact o₁ _ _
  · simp [number, mul_add]
  · have : i = 0 := Subsingleton.elim _ _
    subst this
    have e : number ({((0 : Fin 1), q)} + {(0, reverse q)} : Family (Fin 1)) 0 = num q + num (reverse q) := by simp [number]
    show c k l * number _ 0 = 0
    rw [e, num_reverse, add_neg_cancel, mul_zero]
  · have one : ∀ {W : Type} [DecidableEq W] (i j : W) (q : Stand), number ({(i, q)} : Family W) j = if i = j then num q else 0 := by
      intro W _ i j q; simp [number]
    have b : bank (fun (_ : Fin 1) h => restAt (on (pos h).1 (pos h).2)) h = {((0 : Fin 1), on (pos h).1 (pos h).2)} := by
      unfold bank; rw [Fin.sum_univ_one, (g _ _).1]
    show c k l * number (bank _ h) 0 = ∑ k', ∑ l', c k' l' * (number _ k' * number _ l')
    rw [b, one, if_pos rfl, (g _ _).2, Finset.sum_eq_single k, Finset.sum_eq_single l]
    · rw [one, one, if_pos rfl, if_pos rfl]
    · intro b' _ n; rw [one l b', if_neg (Ne.symm n), mul_zero, mul_zero]
    · intro n; exact absurd (Finset.mem_univ _) n
    · intro b' _ n; refine Finset.sum_eq_zero fun l' _ => ?_; rw [one k b', if_neg (Ne.symm n), zero_mul, mul_zero]
    · intro n; exact absurd (Finset.mem_univ _) n

/-- **7. Leave C out for the rings between, and the mirror comes in** (Auditor 300's `anyTable`, on the eight marks): rings given how the two
stand, each read by itself and the readings added, but read alike when turned right over. -/
theorem without_C_between : ∃ (r : Pair → Hist → Marks) (read : Pair → Stand → GaussianInt),
    (∀ v, ∃ f, Fed f (r v)) ∧ (∀ v q, read v (reverse q) = read v q) ∧
      ∀ h, ∑ v : Pair, read v (outs (r v h)) = num (pos h).1 * star (num (pos h).2) := by
  have ro : ∀ q : Stand, outs (restAt q) = q := by decide
  refine ⟨fun v h => restAt (APFAuditor.Bounds300.traceBit (fun x => decide (x = v)) h),
    fun v s => if bit s then num v.1 * star (num v.2) else 0, fun v => ⟨fun x => !(decide (x = v)), ⟨fun h => ?_, fun b h => ?_⟩⟩, fun v q => ?_, fun h => ?_⟩
  · exact (APFAuditor.Bounds300.nativeStep (fun x => decide (x = v)) h true).1
  · have e := (APFAuditor.Bounds300.nativeStep (fun x => decide (x = v)) h b).2
    dsimp only at e ⊢
    rw [e]
    by_cases c : decide (pos (b :: h) = v) = decide (pos h = v)
    · rw [if_pos c, if_pos (by rw [c])]
    · rw [if_neg c, if_neg (fun k => c (by simpa using k))]
  · dsimp only
    rw [show bit (reverse q) = bit q from (by decide : ∀ a, bit (reverse a) = bit a) q]
  · simp [ro, APFAuditor.Bounds300.bitAt]

/-- **Leave C out for the two, and a ring that goes with one alone comes in.** It is given how the two stand, and is read by its number. -/
theorem without_C_of_the_two : ∃ (f : Pair → Bool) (r : Hist → Marks), Fed f r ∧ ∀ h, num (outs (r h)) = num (pos h).1 := by
  have a : ∀ x : Stand, eightStep (!(x.1 ^^ x.2)) (restAt x) = restAt x ∧ (!((knock x).1 ^^ (knock x).2)) ≠ !(x.1 ^^ x.2) ∧
      restAt (knock x) = (turn (!(x.1 ^^ x.2), restAt x)).2 ∧ outs (restAt x) = x := by decide
  refine ⟨fun v => !(v.1.1 ^^ v.1.2), fun h => restAt (pos h).1, ⟨fun h => (a _).1, fun b h => ?_⟩, fun h => by rw [(a _).2.2.2]⟩
  cases b
  · exact (if_pos rfl).symm
  · exact (a _).2.2.1.trans (if_neg (a _).2.1).symm

theorem all_the_fives : ∀ (d : Stand) (c : Five), Two d c → sum5 c = num d ∧ Two (knock d) (on5 c) ∧ Two (knock (knock (knock d))) (back5 d c) := by
  decide +kernel

/-- **8. "One step at most" is not enough.** Five rings, each of which stays or goes one quarter on at every step of either, hold the mirror
after every run, read by nothing but their sum. They are not given how the two stand: what each does goes by how the others stand. -/
theorem five_rings_hold_the_mirror : (∀ h, sum5 (five h) = num (pos h).1 * star (num (pos h).2)) ∧
    ∀ b h, let c := five h; let c' := five (b :: h)
      (c'.1 = c.1 ∨ c'.1 = knock c.1) ∧ (c'.2.1 = c.2.1 ∨ c'.2.1 = knock c.2.1) ∧ (c'.2.2.1 = c.2.2.1 ∨ c'.2.2.1 = knock c.2.2.1) ∧
        (c'.2.2.2.1 = c.2.2.2.1 ∨ c'.2.2.2.1 = knock c.2.2.2.1) ∧ (c'.2.2.2.2 = c.2.2.2.2 ∨ c'.2.2.2.2 = knock c.2.2.2.2) := by
  have m : ∀ v : Pair, num (mir v) = num v.1 * star (num v.2) ∧ mir (step true v) = knock (mir v) ∧
      mir (step false v) = knock (knock (knock (mir v))) := by decide
  have inv : ∀ h, Two (mir (pos h)) (five h) := by
    intro h
    induction h with
    | nil => decide
    | cons b h ih =>
      cases b
      · show Two (mir (step false (pos h))) (back5 _ _); rw [(m _).2.2]; exact (all_the_fives _ _ ih).2.2
      · show Two (mir (step true (pos h))) (on5 _); rw [(m _).2.1]; exact (all_the_fives _ _ ih).2.1
  have o : ∀ d s q, one5 d s q = q ∨ one5 d s q = knock q := by decide
  refine ⟨fun h => ((all_the_fives _ _ (inv h)).1).trans (m _).1, fun b h => ?_⟩
  cases b
  · exact ⟨o _ _ _, o _ _ _, o _ _ _, o _ _ _, o _ _ _⟩
  · exact ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩

end APFSib.OneSentence

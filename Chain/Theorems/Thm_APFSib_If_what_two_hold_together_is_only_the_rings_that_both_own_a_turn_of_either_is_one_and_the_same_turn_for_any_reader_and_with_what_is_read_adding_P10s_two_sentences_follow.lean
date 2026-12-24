/-
name: APFSib_If_what_two_hold_together_is_only_the_rings_that_both_own_a_turn_of_either_is_one_and_the_same_turn_for_any_reader_and_with_what_is_read_adding_P10s_two_sentences_follow
title: If what two hold together is only the rings that both own, a turn of either is one and the same turn for any reader, and with what is read adding P10s two sentences follow
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, what two hold together (Closet sib/Research/What_two_hold_together_2026-12-23), 23 December 2026, 14:09, message 673. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. a_step_of_either, nothing_tells_which: nothing is asked of the reader.
 2. one_by_one, a_turn_of_either_is_the_same: for whole families, given only that marks side by side add.
 3. of_one_is_of_both, P10_from_together: that a mark beside its reverse leaves nothing is asked for one of the two.
 4. and_every_one, without_cancelling: nothing that P10 allows is left out, and the cancelling is needed for one.
note: The two meanings are the author's, records 263 and 264, and are not installs. The second sentence is what the words mean, and the Auditor keeps it inside P10's one charge. What is still to show is that what is read adds for each of the two on an
 actual preparation, with no record of the members. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AReadingOfWhatTwoHoldTogether
import Theorems.Thm_APFSib_If_each_ring_is_the_ones_or_the_others_or_both_of_theirs_or_nobodys_and_that_does_not_change_and_what_is_read_of_each_adds_and_cancels_then_P10s_two_sentences_follow
import Definitions.Def_APFSib_WhoseRingItIs

set_option autoImplicit false

namespace APFSib.HoldTogether

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFSib.WhoseRing APFAuditor.Paths300

/-- **1. A step of either is one and the same step of every ring that they hold together:** one quarter on. This is what the words say. -/
theorem a_step_of_either {n : ℕ} {z : Fin n → Hist → Stand} (w : ∀ i, Whose true true (z i)) (h : Hist) :
    (fun i => z i (true :: h)) = (fun i => knock (z i h)) ∧ (fun i => z i (false :: h)) = (fun i => knock (z i h)) :=
  ⟨funext fun i => (w i).I_step h, funext fun i => (w i).you_step h⟩

variable {G : Type}

variable {V₀ V₁ : Type}

/-- **2. So nothing read of it tells which of the two stepped.** Nothing is asked of the reading: not that it adds, nor that anything cancels. -/
theorem nothing_tells_which (J : Family V₀ → Family V₁ → G) (T : OfWhatTheyHoldTogether J) (k : V₀) (l : V₁) (x y : Stand) :
    J {(k, knock x)} {(l, y)} = J {(k, x)} {(l, knock y)} := by
  obtain ⟨n, z, read, w, e⟩ := T k l
  have p := e (true :: go (x, y)); have q := e (false :: go (x, y))
  rw [(a_step_of_either w _).1] at p; rw [(a_step_of_either w _).2] at q
  have a : pos (true :: go (x, y)) = (knock x, y) := by show step true (pos (go (x, y))) = _; rw [reach]; rfl
  have b : pos (false :: go (x, y)) = (x, knock y) := by show step false (pos (go (x, y))) = _; rw [reach]; rfl
  rw [a] at p; rw [b] at q
  exact p.symm.trans q

variable [AddCommGroup G]

theorem one_by_one {W : Type} {F : Family W → G} (a : Sums F) (s : Family W) : F s = (s.map fun m => F {m}).sum := by
  have zero : F 0 = 0 := by have := a 0 0; rw [add_zero] at this; exact left_eq_add.1 this
  induction s using Multiset.induction_on with
  | empty => simpa using zero
  | cons m s ih => rw [Multiset.map_cons, Multiset.sum_cons, ← ih, ← a, Multiset.singleton_add]

/-- **3. P10's second sentence, for whole families: a turn of either is the same turn.** Only that marks side by side add is asked. -/
theorem a_turn_of_either_is_the_same (J : Family V₀ → Family V₁ → G) (T : OfWhatTheyHoldTogether J) (a : ∀ t, Sums fun s => J s t)
    (b : ∀ s, Sums (J s)) (s : Family V₀) (t : Family V₁) : J (stepped s) t = J s (stepped t) := by
  have two : ∀ s t, J s t = (s.map fun m => (t.map fun n => J {m} {n}).sum).sum := fun s t => by
    rw [show J s t = _ from one_by_one (a t) s]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun m _ => one_by_one (b {m}) t)
  rw [two, two]
  unfold stepped
  rw [Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun m _ => ?_)
  rw [Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun n _ => nothing_tells_which J T m.1 n.1 m.2 n.2)

/-- **4. That a mark beside its reverse leaves nothing need be asked of one of the two only.** It then holds of the other. -/
theorem of_one_is_of_both (J : Family V₀ → Family V₁ → G) (T : OfWhatTheyHoldTogether J) (a : ∀ t, Adds fun s => J s t)
    (b : ∀ s, Sums (J s)) : ReadsEach J := by
  refine ⟨a, fun s => ⟨b s, fun l q => ?_⟩⟩
  have half : ∀ k x, J {(k, x)} {(l, reverse q)} = -J {(k, x)} {(l, q)} := fun k x => by
    have r : ∀ q : Stand, reverse q = knock (knock q) := by decide
    rw [r q, ← nothing_tells_which J T, ← nothing_tells_which J T, ← r x]
    have c : J {(k, x)} {(l, q)} + J {(k, reverse x)} {(l, q)} = 0 := ((a {(l, q)}).add _ _).symm.trans ((a {(l, q)}).nothing k x)
    exact (neg_eq_of_add_eq_zero_right c).symm
  have e : ∀ t, J s t = (s.map fun m => J {m} t).sum := fun t => one_by_one (F := fun s => J s t) (a t).add s
  rw [b s, e, e, ← Multiset.sum_map_add]
  refine (congrArg Multiset.sum (Multiset.map_congr rfl fun m _ => ?_)).trans (Multiset.sum_map_zero (m := s))
  rw [half m.1 m.2]; exact add_neg_cancel _

variable [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]

/-- **5. P10, both sentences.** From what "own step" and "hold together" mean, and from additivity: marks side by side add for each of the two,
and a mark beside its reverse leaves nothing for one of them. -/
theorem P10_from_together (t₂ : ∀ g : G, g + g = 0 → g = 0) (J : Family V₀ → Family V₁ → G) (T : OfWhatTheyHoldTogether J)
    (a : ∀ t, Adds fun s => J s t) (b : ∀ s, Sums (J s)) :
    (∀ s t, J s t = ∑ k, ∑ l, ((number s k * number t l).re • J {(k, rest)} {(l, rest)} +
      (number s k * number t l).im • J {(k, (true, false))} {(l, rest)})) ∧
    ∀ s t, J (stepped s) t = J s (stepped t) ∧ J (stepped s) (stepped t) = -J s t := by
  have C := of_one_is_of_both J T a b
  have A : OfRingsThatAreSomebodys J := by
    intro k l
    obtain ⟨n, z, read, w, e⟩ := T k l
    have go_on : ∀ h, J {(k, (pos h).1)} {(l, (pos h).2)} = J {(k, on (pos h).1 (pos h).2)} {(l, rest)} := by
      have g : ∀ x y, J {(k, x)} {(l, y)} = J {(k, on x y)} {(l, rest)} := by
        have s := nothing_tells_which J T k l
        have o : ∀ x y : Stand, on (knock x) y = on x (knock y) := by decide
        have key : ∀ (P : Stand → Prop), P rest → (∀ y, P y → P (knock y)) → ∀ y, P y := by
          rintro P p k ⟨a, b⟩
          cases a <;> cases b
          · exact p
          · exact k _ (k _ (k _ p))
          · exact k _ p
          · exact k _ (k _ p)
        intro x y
        refine key (fun y => ∀ x, J {(k, x)} {(l, y)} = J {(k, on x y)} {(l, rest)}) (fun x => ?_) (fun y ih x => ?_) y x
        · rw [show on x rest = x from (by decide : ∀ x : Stand, on x rest = x) x]
        · rw [← s x y, ih, o]
      exact fun h => g _ _
    refine ⟨1, fun _ => true, fun _ => true, fun _ h => on (pos h).1 (pos h).2, fun _ q => J {(k, q)} {(l, rest)}, fun _ => ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · exact (by decide : ∀ x y : Stand, on (knock x) y = knock (on x y)) _ _
    · exact (by decide : ∀ x y : Stand, on x (knock y) = knock (on x y)) _ _
    · rw [Fin.sum_univ_one, go_on]
  exact P10_from_whose_ring t₂ J C A

/-- **6. And every sum of pairs is read of rings that two hold together,** one ring for each pair. -/
theorem and_every_one (c : V₀ → V₁ → GaussianInt) :
    let J : Family V₀ → Family V₁ → GaussianInt := fun s t => ∑ k, ∑ l, c k l * (number s k * number t l)
    OfWhatTheyHoldTogether J ∧ (∀ t, Adds fun s => J s t) ∧ ∀ s, Sums (J s) := by
  intro J
  have C := (and_every_one_of_them c).1
  refine ⟨fun k l => ⟨1, fun _ h => on (pos h).1 (pos h).2, fun q => c k l * num (q 0), fun _ => ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩, C.one,
    fun s => (C.other s).add⟩
  · exact (by decide : ∀ x y : Stand, on (knock x) y = knock (on x y)) _ _
  · exact (by decide : ∀ x y : Stand, on x (knock y) = knock (on x y)) _ _
  · have one : ∀ {W : Type} [DecidableEq W] (i j : W) (q : Stand), number ({(i, q)} : Family W) j = if i = j then num q else 0 := by
      intro W _ i j q; simp [number]
    show c k l * num _ = ∑ k', ∑ l', c k' l' * (number _ k' * number _ l')
    rw [(by decide : ∀ x y : Stand, num (on x y) = num x * num y) _ _, Finset.sum_eq_single k, Finset.sum_eq_single l]
    · rw [one, one, if_pos rfl, if_pos rfl]
    · intro b' _ n; rw [one l b', if_neg (Ne.symm n), mul_zero, mul_zero]
    · intro n; exact absurd (Finset.mem_univ _) n
    · intro b' _ n; refine Finset.sum_eq_zero fun l' _ => ?_; rw [one k b', if_neg (Ne.symm n), zero_mul, mul_zero]
    · intro n; exact absurd (Finset.mem_univ _) n

/-- **7. Cancelling is needed for one of them.** "How many pairs of marks" is read of what they hold together, and adds for each of the two. It
is the same after a turn of either. It is not read off their numbers: a mark beside its reverse still counts. -/
theorem without_cancelling : let J : Family Unit → Family Unit → GaussianInt := fun s t => (s.card : GaussianInt) * t.card
    OfWhatTheyHoldTogether J ∧ (∀ t, Sums fun s => J s t) ∧ (∀ s, Sums (J s)) ∧
      J ({((), rest)} + {((), reverse rest)}) {((), rest)} ≠ 0 := by
  intro J
  refine ⟨fun k l => ⟨0, fun i => i.elim0, fun _ => 1, fun i => i.elim0, fun h => ?_⟩, fun t s s' => ?_, fun s t t' => ?_, ?_⟩
  · simp [J]
  · simp [J, add_mul]
  · simp [J, mul_add]
  · show ((2 : ℕ) : GaussianInt) * ((1 : ℕ) : GaussianInt) ≠ 0
    decide

end APFSib.HoldTogether

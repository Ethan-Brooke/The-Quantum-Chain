/-
name: APFSib_What_is_there_is_the_pairs_of_two_numbers_and_nothing_more_exactly_when_no_ring_is_ones_alone_and_each_way_of_the_one_has_a_ring_with_each_way_of_the_other
title: What is there is the pairs of two numbers and nothing more exactly when no ring is ones alone and each way of the one has a ring with each way of the other
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, at one place, every ring, two members and each way with each way (Closet sib/Research, four folders of 2026-12-23), 23 December 2026, 16:09 to 16:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 one_act, with_a_ring_of_ones_own, P10_of_everything_there, exactly_his_two_words, everybodys, there_is_such_a_place.
note: The two sentences are premises, the author's words as Sib reads them, and are as strong as P10. P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TwoAtOnePlaceWithEveryRingBothOfTheirsAndEachWayWithEach
import Theorems.Thm_APFSib_A_step_of_all_of_the_one_is_the_same_act_on_everything_there_as_a_step_of_all_of_the_other_exactly_when_no_ring_is_ones_alone
import Definitions.Def_APFSib_AllTheRingsOfASideAndTheRingsOfOneOfItsWays

set_option autoImplicit false

namespace APFSib.EveryRing

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFSib.Nowhere APFBuilder.TheCommonKnock651

open APFSib.EverybodysRing APFSib.AtOnePlace

variable {A B ι X : Type}

/-- **1. My step and yours are one act, of everything that is there,** whatever state it is in. -/
theorem one_act {a : ι → Option A} {b : ι → Option B} (h : TwoAtOnePlace a b) (q : Rings ι) :
    turn (allOf a) q = turn (allOf b) q ∧ turn (allOf a) q = fun r => knock (q r) := by
  refine ⟨(one_act_iff a b).2 (fun r => (h.1 r).1.trans (h.1 r).2.symm) q, ?_⟩
  funext r; rw [at_a_ring, show allOf a r = true from (h.1 r).1, if_pos rfl]

/-- **2. With one ring that is one's alone it fails, on both counts.** That ring takes my step and not yours, so it tells who stepped. And go one on for the
one and one back for the other: every ring of both is where it was, and that ring is not. So the pairs are then not all that is there. -/
theorem with_a_ring_of_ones_own (a : ι → Option A) (b : ι → Option B) (q : ι → Stand) (r₀ : ι) (k : A) (m : a r₀ = some k) (n : b r₀ = Option.none) :
    (∀ s, turn (allOf a) s ≠ turn (allOf b) s) ∧
    ∀ x y, (∀ r, (a r).isSome = true → (b r).isSome = true → stands a b q (fun k => knock (x k)) (fun l => back (y l)) r = stands a b q x y r) ∧
      stands a b q (fun k => knock (x k)) (fun l => back (y l)) r₀ ≠ stands a b q x y r₀ := by
  constructor
  · intro s e
    have h := congrFun e r₀
    rw [at_a_ring, at_a_ring, show allOf a r₀ = true by simp [allOf, m], show allOf b r₀ = false by simp [allOf, n]] at h
    exact (by decide : ∀ s : Stand, knock s ≠ s) _ h
  · intro x y
    constructor
    · intro r p p'
      obtain ⟨i, e⟩ := Option.isSome_iff_exists.1 p
      obtain ⟨j, e'⟩ := Option.isSome_iff_exists.1 p'
      simp only [stands, e, e', Option.elim]
      exact (by decide : ∀ s t c : Stand, on (on (knock s) (back t)) c = on (on s t) c) _ _ _
    · simp only [stands, m, n, Option.elim]
      exact (by decide : ∀ s c : Stand, on (on (knock s) rest) c ≠ on (on s rest) c) _ _

/-- **3. Everything that is there is the pairs of their two numbers.** `drawn` puts marks on every ring of the place. If neither family is recorded, whatever
is read of all of it goes by the pairs and by nothing more, and all the pairs are there. A turn of either is the same turn of all of it. -/
theorem P10_of_everything_there [DecidableEq A] [DecidableEq B] [DecidableEq ι] [Fintype ι] [Fintype A] {a : ι → Option A} {b : ι → Option B}
    (h : TwoAtOnePlace a b) (q : ι → Stand) :
    ∃ (a' : ι → A) (b' : ι → B), (∀ r, a r = some (a' r) ∧ b r = some (b' r)) ∧
      (∀ s s' : Family A, ∀ t t' : Family B, number (drawn a' b' q (together s t)) = number (drawn a' b' q (together s' t')) ↔
        ∀ k l, number s k * number t l = number s' k * number t' l) ∧
      (∀ R : Family ι → X, (∀ t, OnlyThrough fun s => R (drawn a' b' q (together s t))) → (∀ s, OnlyThrough fun t => R (drawn a' b' q (together s t))) →
        ∀ s s' t t', (∀ k l, number s k * number t l = number s' k * number t' l) →
          R (drawn a' b' q (together s t)) = R (drawn a' b' q (together s' t'))) ∧
      ∀ s t, drawn a' b' q (together (stepped s) t) = drawn a' b' q (together s (stepped t)) := by
  have ea : ∀ r, a r = some ((a r).get (h.1 r).1) := fun r => (Option.some_get _).symm
  have eb : ∀ r, b r = some ((b r).get (h.1 r).2) := fun r => (Option.some_get _).symm
  have w : ∀ k l, ∃ r, (a r).get (h.1 r).1 = k ∧ (b r).get (h.1 r).2 = l := fun k l => by
    obtain ⟨r, e, e'⟩ := h.2 k l
    exact ⟨r, Option.some_injective _ ((ea r).symm.trans e), Option.some_injective _ ((eb r).symm.trans e')⟩
  refine ⟨fun r => (a r).get (h.1 r).1, fun r => (b r).get (h.1 r).2, fun r => ⟨ea r, eb r⟩, fun s s' t t' => ?_, fun R u v s s' t t' e => ?_, fun s t => ?_⟩
  · exact (first_sentence (X := Unit) _ _ q w s s' t t').1
  · exact (first_sentence _ _ q w s s' t t').2 R u v e
  · exact second_sentence _ _ q s t

/-- **4. And it is exactly the author's two words.** "What is there is the pairs of their two numbers, all of them, and nothing more", said of everything at
the place, holds just when no ring is one's alone and each way has a ring with each way. A ring of neither may be there. -/
theorem exactly_his_two_words [DecidableEq A] [DecidableEq B] (a : ι → Option A) (b : ι → Option B) :
    (∀ n n' m m', (∀ r, onIt a b n m r = onIt a b n' m' r) ↔ ∀ k l, n k * m l = n' k * m' l) ↔
      (∀ r, (a r).isSome = (b r).isSome) ∧ ∀ k l, ∃ r, a r = some k ∧ b r = some l := by
  constructor
  · intro h
    have alone : ∀ r, (a r).isSome = (b r).isSome := by
      intro r
      rcases ha : a r with _ | k <;> rcases hb : b r with _ | l
      · rfl
      · have e := (h 0 0 (Pi.single l 1) 0).2 (fun k l' => by simp) r
        simp [onIt, ha, hb] at e
      · have e := (h (Pi.single k 1) 0 0 0).2 (fun k' l => by simp) r
        simp [onIt, ha, hb] at e
      · rfl
    refine ⟨alone, fun k l => ?_⟩
    by_contra c
    push Not at c
    have e := (h (Pi.single k 1) 0 (Pi.single l 1) 0).1 (fun r => by
      have q := alone r
      rcases ha : a r with _ | k' <;> rcases hb : b r with _ | l'
      · simp [onIt, ha, hb]
      · rw [ha, hb] at q; cases q
      · rw [ha, hb] at q; cases q
      · simp only [onIt, ha, hb, Option.elim, Pi.zero_apply, mul_zero]
        by_cases i : k' = k
        · subst i
          have j : l' ≠ l := fun j => c r ha (by rw [hb, j])
          rw [Pi.single_eq_of_ne j, mul_zero]
        · rw [Pi.single_eq_of_ne i, zero_mul]) k l
    simp at e
  · rintro ⟨alone, w⟩ n n' m m'
    constructor
    · intro e k l
      obtain ⟨r, ha, hb⟩ := w k l
      simpa [onIt, ha, hb] using e r
    · intro e r
      have q := alone r
      rcases ha : a r with _ | k <;> rcases hb : b r with _ | l
      · simp [onIt, ha, hb]
      · rw [ha, hb] at q; cases q
      · rw [ha, hb] at q; cases q
      · simpa [onIt, ha, hb] using e k l

/-- **5. And of any number.** Where every ring is everybody's, a step of any one is one and the same act as a step of any other, of everything there. -/
theorem everybodys {N : Type} {W : N → Type} (c : (i : N) → ι → Option (W i)) (h : ∀ i r, (c i r).isSome = true) (i j : N) (q : Rings ι) :
    turn (allOf (c i)) q = turn (allOf (c j)) q :=
  (one_act_iff (c i) (c j)).2 (fun r => (h i r).trans (h j r).symm) q

/-- **6. There is such a place:** a ring for each way of the one with each way of the other. -/
theorem there_is_such_a_place : TwoAtOnePlace (fun r : A × B => some r.1) (fun r : A × B => some r.2) :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun k l => ⟨(k, l), rfl, rfl⟩⟩

end APFSib.EveryRing

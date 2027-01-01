/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Adding

/-!
**The strip outside, and more strips than two.**

A record is told against another strip. On the page that is ring `0`, which stands outside the others. Here it is asked if the sentences hold of what is told against it.
-/

set_option autoImplicit false

namespace Forcing

open Minimal.Stages (Reading)
open Simple (turn Bits step)
open Minimal (told Moves)

/-- the one mover: it exchanges the occupant's two strips, and leaves the strip outside alone -/
def itsOwn : Fin 1 → Equiv.Perm (Fin 3) := fun _ => Equiv.swap 1 2

/-- what is told of the occupant's two strips against the strip outside -/
def toldMarks (x : Bits 3) : Fin 2 × Bool → Bool := marks (n := 2) fun a => told (x 0) (x a.succ)

/-- **One occupant and a strip outside it.** Three strips on the page, nothing recorded, and the steps are those that leave the strip outside alone: each of the two goes one place on, or they are exchanged -/
@[reducible] def besideOne : System (Fin 2 × Bool) where
  X := Bits 3
  reads := toldMarks
  Step := Fin 3
  does := fun s x => match s with
    | 0 => step itsOwn (.inl 1) x
    | 1 => step itsOwn (.inl 2) x
    | 2 => step itsOwn (.inr 0) x

/-- each of its steps does leave the strip outside alone -/
theorem outside_stays : ∀ (s : Fin 3) (x : Bits 3), besideOne.does s x 0 = x 0 := by decide +kernel

/-- **What is told against a strip outside meets every sentence.** The two are an occupant, there is one way round, and at one price for each record raw no bill changes -/
theorem told_against_a_strip_outside : Occupant besideOne ∧ OneWay besideOne ∧ NothingLost besideOne ∧ NoBillChanges (fun K : Finset (Fin 2 × Bool) => (K.card : ℝ)) besideOne := by
  have lost : ∀ (s : Fin 3) (x y : Bits 3), same (toldMarks (besideOne.does s x)) (toldMarks (besideOne.does s y)) = same (toldMarks x) (toldMarks y) := by decide +kernel
  refine ⟨⟨⟨?_, ?_⟩, ([2] : List (Fin 3)), ?_⟩, ?_, lost, fun s x y => ?_⟩
  · show ∀ o, ∃ x : Bits 3, toldMarks x = o
    intro o
    refine ⟨![(false, false), (o (0, false), o (0, true)), (o (1, false), o (1, true))], ?_⟩
    funext ⟨a, b⟩; revert a; rw [Fin.forall_fin_two]; cases b <;> exact ⟨rfl, rfl⟩
  · have : ∀ (a : Fin 2) (x : Bits 3) (b : Fin 2), strip (toldMarks (besideOne.go (if a = 0 then ([0] : List (Fin 3)) else [1]) x)) b = if b = a then turn (strip (toldMarks x) b) else strip (toldMarks x) b := by decide +kernel
    exact fun a => ⟨_, this a⟩
  · show ∀ x : Bits 3, strip (toldMarks (besideOne.go ([2] : List (Fin 3)) x)) 0 = strip (toldMarks x) 1 ∧ strip (toldMarks (besideOne.go ([2] : List (Fin 3)) x)) 1 = strip (toldMarks x) 0
    decide +kernel
  · show ∀ (s : Fin 3) (x y : Bits 3), (∀ a, strip (toldMarks y) a = turn (strip (toldMarks x) a)) → ∀ a, strip (toldMarks (besideOne.does s y)) a = turn (strip (toldMarks (besideOne.does s x)) a)
    decide +kernel
  · show ((kept _ _).card : ℝ) = ((kept _ _).card : ℝ)
    rw [kept_card, kept_card]; exact congrArg _ (lost s x y)

/-- **But the strip outside can't be one of those exchanged.** Exchange it with one of the occupant's two, on both of two pages. They were told alike at two sides of the four, and are now told alike at none -/
theorem not_the_strip_outside : ∃ x y : Bits 3, same (toldMarks x) (toldMarks y) = 2 ∧ same (toldMarks fun a => x (Equiv.swap 0 1 a)) (toldMarks fun a => y (Equiv.swap 0 1 a)) = 0 :=
  ⟨fun _ => (false, false), ![(false, false), (true, true), (false, false)], by decide, by decide⟩

/-- **More strips than two.** Take any number of strips of which every two can be exchanged: every two are an occupant. Then any of them can come to stand as any other stood, and all that was shown of strips holds -/
theorem every_two_an_occupant {n : ℕ} {C : System (Fin n × Bool)} (two : ∀ a a', a ≠ a' → ∃ w, ∀ x, strip (C.reads (C.go w x)) a = strip (C.reads x) a' ∧ strip (C.reads (C.go w x)) a' = strip (C.reads x) a) : AllAlike C := fun a a' => by
  by_cases e : a = a'
  · subst e; exact ⟨[], fun _ => rfl⟩
  · obtain ⟨w, h⟩ := two a a' e; exact ⟨w, fun x => (h x).1⟩

/-- **Every way at once is nothing.** Take the lot of every reading there is, once each. It tells what an empty lot tells: every way in it has its reverse in it too -/
theorem every_way_at_once_is_nothing {S : Type} [Fintype S] [DecidableEq S] {V : Finset S → ℝ} {ε : ℝ} (h : ∀ K, V K = ε * K.card) : ToldAlike V (Finset.univ : Finset (S → Bool)).toList [] := by
  have z : ∀ p : S, net (Finset.univ : Finset (S → Bool)).toList p = 0 := fun p => by
    rw [net, Finset.sum_map_toList]
    have e : ∑ x : S → Bool, sg (x p) = ∑ x : S → Bool, sg (over x p) :=
      (Function.Involutive.bijective (f := over (S := S)) fun x => by funext q; simp [over]).sum_comp (fun x : S → Bool => sg (x p)) |>.symm
    have m : ∑ x : S → Bool, sg (over x p) = - ∑ x : S → Bool, sg (x p) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by cases c : x p <;> simp [over, sg, c]
    linarith
  intro e e'
  simp only [lot_bill h, z]; simp [net]

/-- and so are the four places that one strip runs through, taken together -/
theorem one_strips_four_places (p : Bool × Bool) (b : Bool) : ((List.range 4).map fun k => sg (if b then (turn^[k] p).2 else (turn^[k] p).1)).sum = 0 := by
  obtain ⟨c, d⟩ := p; cases b <;> cases c <;> cases d <;> simp [List.range, List.range.loop, turn, sg]

end Forcing
#print axioms Forcing.told_against_a_strip_outside
#print axioms Forcing.not_the_strip_outside
#print axioms Forcing.every_two_an_occupant
#print axioms Forcing.every_way_at_once_is_nothing
#print axioms Forcing.one_strips_four_places

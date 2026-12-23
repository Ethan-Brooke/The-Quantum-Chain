/-
name: APFBuilder_if_who_stepped_has_no_side_given_what_two_held_before_and_hold_after_then_what_they_hold_is_the_sum_and_the_difference_gives_it_a_side
title: If who stepped has no side, given what two held before and hold after, then what they hold is the sum, and the difference gives it a side
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the author's words of 09:53 ("the lattice path that is taken vs available"), 10:02 ("What would Feynman suggest and why?"), 10:07 ("We can derive the answer") and 10:16 ("check in
 with sib"); research, under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 B06: "every member of the group has no side", in the tree's `NoSide`, said of the yes or no "the first is the one that stepped".
 1. no_mark_says_it: where a hop leaves its axis and side alone, nothing read of the marks tells which of two went on as which.
 2. joint_in_what_they_do, the_difference_says_who: let what two hold be joint. It is the sum exactly when who stepped has no side. The difference gives it a side.
 3. which_goes_on_as_which_is_not_in_it, P10_from_who_stepped: then a change of tails is not in what they hold, and a turn of either leaves the two holding the same, with "joint" not asked of the state as well.
 4. Attacks. B06s_own_world_meets_it: the tree's world of two places and one joint record meets the clause. with_the_second_read_back: with the second's step counted the other way round it gives the difference.
    if_the_sense_is_not_given: if a step and a step back are not told apart, the clause does not choose.
note: That B06's clause is said of what the two do, and not only of how they stand, is a reading. It uses the one orientation, the same in every occupant. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_AStepOfOneOfTwoWithWhatTheyHeldBeforeItAndHoldAfter
import Theorems.Thm_APFBuilder_where_two_paths_meet_what_two_hold_is_the_sum_exactly_when_which_goes_on_as_which_is_not_in_it_and_one_sign_for_every_meeting_does_not_help_the_difference
import Definitions.Def_APFBuilder_ATailsChangeWhereTwoPathsMeet

set_option autoImplicit false

namespace APFBuilder.WhoSteppedHasNoSide

open APFSib.TheForkOnAnyRings APFBuilder.TheRingTheyHold APFBuilder.ThePassAndTheBill APFBuilder.TakenAndOpen

open APFBuilder.WhereTwoPathsMeet APFOriented APFPaper1.RecordOccupant

variable {m n : ℕ} {X Y : Type*}

/-- **1. No mark at the place says it.** Let a hop's mark be its axis and side alone. Then whatever is read of the marks that the two have
left is the same, whichever of them went on as which. -/
theorem no_mark_says_it (ρ : Drawing (Fin 1 × Bool) → Y) (p p' q q' : List Bool) :
    ρ (runDrawing (asOne (p ++ p') (q ++ q'))) = ρ (runDrawing (asOne (p ++ q') (q ++ p'))) := by
  refine congrArg ρ (funext fun a => ?_)
  have e : (p ++ p' ++ (q ++ q')).Perm (p ++ q' ++ (q ++ p')) := by
    rw [List.perm_iff_count]; intro b; simp only [List.count_append]; omega
  show (((asOne (p ++ p') (q ++ q')).count a : ℕ) : ℤ) = ((asOne (p ++ q') (q ++ p')).count a : ℕ)
  rw [(show (asOne (p ++ p') (q ++ q')).Perm (asOne (p ++ q') (q ++ p')) from e.map _).count_eq]

theorem open_iff (r : Turns m n → X) : WhoSteppedIsOpen r ↔ ∀ x, held r (x + one₁) = held r (x + one₂) := by
  constructor
  · intro h x
    obtain ⟨_, ⟨y, b⟩, hy, e⟩ := h (x, true)
    have b0 : b = false := e
    have q := hy _ (Finset.mem_singleton_self _)
    have q1 : held r y = held r x := congrArg Prod.fst q
    have q2 : held r (y + step b) = held r (x + one₁) := congrArg Prod.snd q
    rw [b0] at q2
    exact q2.symm.trans (every_step_goes_with_it r q1 one₂)
  · rintro h ⟨x, b⟩
    refine ⟨⟨(x, true), fun w hw => ?_, rfl⟩, ⟨(x, false), fun w hw => ?_, rfl⟩⟩ <;> rw [Finset.mem_singleton.1 hw] <;>
      refine Prod.ext rfl ?_ <;> cases b
    · exact h x
    · rfl
    · rfl
    · exact (h x).symm

/-- **2. Then it is the sum, and only then.** Let what two hold be joint. It is the sum exactly when who stepped has no side. -/
theorem joint_in_what_they_do [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r) : IsSum r ↔ WhoSteppedIsOpen r := by
  rw [open_iff]
  constructor
  · intro s x
    refine (s _ _).2 fun i j => ?_
    show x.1 i + 1 + (x.2 j + 0) = x.1 i + 0 + (x.2 j + 1); ring
  · intro o
    refine (the_pass_decides r h).1.2 fun x => ?_
    have := o (x - one₂)
    have a : x - one₂ + (one₁ : Turns m n) = x + pass := by rw [pass]; abel
    have b : x - one₂ + (one₂ : Turns m n) = x := by abel
    rwa [a, b] at this

/-- **3. The difference says who.** Given what they held before and after, it gives "the first is the one that stepped" a side. So of the two
that the fork leaves, it is the one that speaks of one alone. -/
theorem the_difference_says_who [NeZero m] [NeZero n] (r : Turns m n → X) (d : IsDifference r) (x : Turns m n) (b : Bool) :
    HasSide theFirstStepped (fun w s' => beforeAndAfter r s' = w) {beforeAndAfter r (x, b)} () b := by
  refine ⟨⟨(x, b), fun w hw => (Finset.mem_singleton.1 hw).symm⟩, ?_⟩
  rintro ⟨y, c⟩ hy
  have q := hy _ (Finset.mem_singleton_self _)
  have q1 := (d _ _).1 (congrArg Prod.fst q : held r y = held r x) 0 0
  have q2 := (d _ _).1 (congrArg Prod.snd q : held r (y + step c) = held r (x + step b)) 0 0
  show c = b
  cases b <;> cases c
  · rfl
  · exfalso
    have q3 : y.1 0 + 1 - (y.2 0 + 0) = x.1 0 + 0 - (x.2 0 + 1) := q2
    have : (1 : ZMod 4) = -1 := by linear_combination q3 - q1
    revert this; decide
  · exfalso
    have q3 : y.1 0 + 0 - (y.2 0 + 1) = x.1 0 + 1 - (x.2 0 + 0) := q2
    have : (-1 : ZMod 4) = 1 := by linear_combination q3 - q1
    revert this; decide
  · rfl

/-- **4. And then which goes on as which is not in what they hold.** With 1, the answer to the question is no, in both places where a fact
could be. -/
theorem which_goes_on_as_which_is_not_in_it (r : Turns m n → X) (o : WhoSteppedIsOpen r) : TailsMayBeChanged r := by
  have p : ∀ x, held r (x + pass) = held r x := fun x => by
    have := (open_iff r).1 o (x - one₂)
    have a : x - one₂ + (one₁ : Turns m n) = x + pass := by rw [pass]; abel
    have b : x - one₂ + (one₂ : Turns m n) = x := by abel
    rwa [a, b] at this
  have many : ∀ (k : ℕ) x, held r (x + k • (pass : Turns m n)) = held r x := by
    intro k
    induction k with
    | zero => intro x; rw [zero_smul, add_zero]
    | succ k ih => intro x; rw [succ_nsmul, ← add_assoc, p, ih]
  have go : ∀ x u v, held r (x + came u v) = held r (x + (fun _ => turn u + turn v, 0)) := fun x u v => by
    rw [← many (-(turn v)).val (x + (fun _ => turn u + turn v, 0))]
    refine congrArg (held r) (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
    · show x.1 i + turn u = x.1 i + (turn u + turn v) + (-(turn v)).val • ((1 : ZMod 4) - 0)
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]; ring
    · show x.2 j + turn v = x.2 j + 0 + (-(turn v)).val • ((0 : ZMod 4) - 1)
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]; ring
  intro x a a' b b'
  rw [go, go]
  refine congrArg (fun t : ZMod 4 => held r (x + ((fun _ => t, 0) : Turns m n))) ?_
  simp only [turn_append]; ring

/-- **5. P10's second sentence, and "joint" need not be asked of the state.** Let each keep how its own rings stand, let a ring turned right
over be told, and let who stepped have no side. Then what they hold is the sum, it is joint, and a turn of either leaves the two holding the
same. -/
theorem P10_from_who_stepped [NeZero m] [NeZero n] (r : Turns m n → X)
    (k₁ : ∀ x y, held r x = held r y → ∀ i i', x.1 i - x.1 i' = y.1 i - y.1 i')
    (k₂ : ∀ x y, held r x = held r y → ∀ j j', x.2 j - x.2 j' = y.2 j - y.2 j')
    (told : ∃ x, held r (x + (one₁ + one₁)) ≠ held r x) (o : WhoSteppedIsOpen r) :
    IsSum r ∧ IsJoint r ∧ ∀ x, held r (x + one₁) = held r (x + one₂) := by
  have t := which_goes_on_as_which_is_not_in_it r o
  have s : IsSum r := taken_is_enough r k₁ k₂ told fun x p q p' q' e => by
    have go : ∀ u v, held r (x + came u v) = held r (x + came (u ++ v) []) := fun u v => by
      have := t x u [] [] v
      simpa using this
    rw [go p q, go p' q']
    exact congrArg (fun w : ZMod 4 => held r (x + ((fun _ => w, fun _ => turn []) : Turns m n))) (turn_perm e)
  exact ⟨s, of_sum r s, (open_iff r).1 o⟩

theorem B06s_own_world_meets_it (x : Fin 2 → Bool) (i : Bool) :
    NoSide (fun (_ : Unit) (s : (Fin 2 → Bool) × Bool) => s.2) (fun w s => kept s = w) {kept (x, i)} () := by
  have h : ∀ (x : Fin 2 → Bool) (i j : Bool), kept (x, j) = kept (x, i) := by decide
  exact ⟨⟨(x, true), fun w hw => (h x i true).trans (Finset.mem_singleton.1 hw).symm, rfl⟩,
    ⟨(x, false), fun w hw => (h x i false).trans (Finset.mem_singleton.1 hw).symm, rfl⟩⟩

/-- **7. The one orientation does work here.** Count the second's step the other way round. Then the same clause gives the difference, and only
the difference. So "a step" has to be the same way round in both: the installed sentence, "one orientation, the same in every occupant". -/
theorem with_the_second_read_back [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r) :
    IsDifference r ↔ ∀ x, held r (x + one₁) = held r (x - one₂) := by
  rw [the_difference_stands_still r h]
  constructor
  · intro s x
    have := s (x - one₂)
    have a : x - one₂ + one₁ + (one₂ : Turns m n) = x + one₁ := by abel
    rwa [a] at this
  · intro o x
    have := o (x + one₂)
    have a : x + one₂ + (one₁ : Turns m n) = x + one₁ + one₂ := by abel
    have b : x + one₂ - (one₂ : Turns m n) = x := by abel
    rwa [a, b] at this

/-- **8. And that it was a step has to be given.** If a step and a step back are not told apart, who stepped is open for the difference too, and
the clause does not choose. -/
theorem if_the_sense_is_not_given [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r) (x : Turns m n) (p : Bool × Bool) :
    ∃ q : Bool × Bool, q.1 ≠ p.1 ∧ held r (x + stepOrBack q) = held r (x + stepOrBack p) := by
  rcases the_fork r h with s | d
  · refine ⟨(!p.1, p.2), Bool.not_ne_self p.1, (s _ _).2 fun i j => ?_⟩
    obtain ⟨w, f⟩ := p
    cases w <;> cases f
    · show x.1 i + -1 + (x.2 j + -0) = x.1 i + -0 + (x.2 j + -1); ring
    · show x.1 i + 1 + (x.2 j + 0) = x.1 i + 0 + (x.2 j + 1); ring
    · show x.1 i + -0 + (x.2 j + -1) = x.1 i + -1 + (x.2 j + -0); ring
    · show x.1 i + 0 + (x.2 j + 1) = x.1 i + 1 + (x.2 j + 0); ring
  · refine ⟨(!p.1, !p.2), Bool.not_ne_self p.1, (d _ _).2 fun i j => ?_⟩
    obtain ⟨w, f⟩ := p
    cases w <;> cases f
    · show x.1 i + 1 - (x.2 j + 0) = x.1 i + -0 - (x.2 j + -1); ring
    · show x.1 i + -1 - (x.2 j + -0) = x.1 i + 0 - (x.2 j + 1); ring
    · show x.1 i + 0 - (x.2 j + 1) = x.1 i + -1 - (x.2 j + -0); ring
    · show x.1 i + -0 - (x.2 j + -1) = x.1 i + 1 - (x.2 j + 0); ring

end APFBuilder.WhoSteppedHasNoSide

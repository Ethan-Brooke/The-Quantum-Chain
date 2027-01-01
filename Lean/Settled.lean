/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import HalfExchange

/-!
**What a record doesn't show stays unsettled.**
The question: can it be proved that what a record does not show stays unsettled?
What is used is one sentence, said both ways: a distinction is drawn exactly when its record is kept (the fifth sentence of `MinimalNine`).
1. So a strip with records may go round only among the places that agree with them (what is recorded is held), and it goes round among all of them (what is held is recorded). That settles what its own step does: with one record it goes to and fro between two places. There is no other rule.
2. The places left are halved by each record. That is the price: one record, one halving.
3. What the record doesn't show comes to nothing when the places left are added up.
4. If the rule is read both ways at each question too, so that whatever a question finds is recorded, then no way of asking an occupant that has had one moment, however clever, is right more than half the time about how its strips stand. That is quantum theory's own limit (`at_most_half`).
-/
set_option autoImplicit false
open Complex

namespace Minimal.Stages.Own
open Simple (turn val)

abbrev Spot : Type := Bool × Bool
/-- what the records show of a place: which of the two outputs have a record -/
def seenBy (r : Bool × Bool) (x : Spot) : Option Bool × Option Bool := (if r.1 then some x.1 else none, if r.2 then some x.2 else none)
/-- the step that is left to a strip with those records: a quarter on, or to and fro, or none -/
def ownStep (r : Bool × Bool) (x : Spot) : Spot := match r with
  | (false, false) => turn x
  | (true, false) => (x.1, !x.2)
  | (false, true) => (!x.1, x.2)
  | (true, true) => x

/-- **what is recorded is held:** the step leaves alone what the records show -/
def KeepsRecords (r : Bool × Bool) (f : Spot → Spot) : Prop := ∀ x, seenBy r (f x) = seenBy r x
/-- **what is held is recorded:** any yes or no about the strip that the step leaves alone can be read off the records -/
def HoldsNothingElse (r : Bool × Bool) (f : Spot → Spot) : Prop := ∀ d : Spot → Bool, (∀ x, d (f x) = d x) → ∀ x y, seenBy r x = seenBy r y → d x = d y

/-- the step that is left does both -/
theorem own_step_does (r : Bool × Bool) : KeepsRecords r (ownStep r) ∧ HoldsNothingElse r (ownStep r) := by
  constructor
  · unfold KeepsRecords; revert r; decide
  · unfold HoldsNothingElse; revert r; decide

/-- and it can be taken back -/
theorem can_be_taken_back (r : Bool × Bool) : Function.Bijective (ownStep r) := by revert r; decide

/-- **1. There is no other rule.** With a record of one output, a step that can be taken back and does both is the to and fro. With records of both it is no step at all -/
theorem no_other_rule (r : Bool × Bool) (h : r ≠ (false, false)) (f : Equiv.Perm Spot) (a : KeepsRecords r f) (b : HoldsNothingElse r f) : ∀ x, f x = ownStep r x := by
  -- if the step left the strip where it is at `x`, being at `x` would be held
  have moved : r ≠ (true, true) → ∀ x, f x ≠ x := fun nr x e => by
    have k : ∀ y, decide (f y = x) = decide (y = x) := fun y => decide_eq_decide.2 ⟨fun q => f.injective (q.trans e.symm), fun q => by rw [q, e]⟩
    have := b (fun y => decide (y = x)) k x (ownStep r x) (((own_step_does r).1 x).symm)
    have n : ownStep r x ≠ x := (by decide : ∀ r x, r ≠ (true, true) → r ≠ (false, false) → ownStep r x ≠ x) r x nr h
    simp [n] at this
  intro x
  have s := a x
  rcases r with ⟨_ | _, _ | _⟩
  · exact absurd rfl h
  · have m := moved (by decide) x; revert s m; generalize f x = y; revert x y; decide
  · have m := moved (by decide) x; revert s m; generalize f x = y; revert x y; decide
  · revert s; generalize f x = y; revert x y; decide

/-- with no record, the step that does both goes through all four places -/
theorem raw_goes_through_all (f : Equiv.Perm Spot) (b : HoldsNothingElse (false, false) f) (x y : Spot) : ∃ k : ℕ, (f ^ k) x = y := by
  have h := b (fun z => decide (f.SameCycle x z)) (fun z => decide_eq_decide.2 Equiv.Perm.sameCycle_apply_right) x y rfl
  have : f.SameCycle x y := by simpa [Equiv.Perm.SameCycle.refl] using h
  obtain ⟨k, -, hk⟩ := this.exists_pow_eq''
  exact ⟨k, hk.2⟩

/-- **as the page is now, one record holds more than it shows.** It stops the strip altogether. Then the other output is held as well, and no record shows it -/
theorem held_for_nothing : ¬ HoldsNothingElse (true, false) id := by unfold HoldsNothingElse; decide

/-- **2. One record, one halving:** the places that the strip goes round among are four, two or one -/
theorem halved (r : Bool × Bool) (x : Spot) : (Finset.univ.filter fun y : Spot => seenBy r y = seenBy r x).card * 2 ^ (r.1.toNat + r.2.toNat) = 4 ∧
    ∀ y, seenBy r y = seenBy r x → ∃ k < 4, (ownStep r)^[k] x = y := by revert r x; decide

/-- **3. What isn't shown comes to nothing.** Add up the numbers of the places that the strip still goes round among. A recorded output gives its part, and the other gives none -/
theorem what_is_left_of_it (r : Bool × Bool) (x : Spot) : (∑ k ∈ Finset.range 4, val ((ownStep r)^[k] x)) = (if r.1 then 4 * ((val x).re : ℂ) else 0) + (if r.2 then 4 * ((val x).im : ℂ) else 0) * I := by
  have s := I_sq
  rcases r with ⟨_ | _, _ | _⟩ <;> rcases x with ⟨_ | _, _ | _⟩ <;> simp [Finset.sum_range_succ, ownStep, turn, val] <;> ring

/-- a strip with one record can always be brought to stand marked at both outputs, and be recorded in full. (As the page is now it can't: from `(1, 0)` with a record of the first, nothing more can be done.) -/
theorem always_to_the_full (i : Bool) (x : Spot) (h : (if i then x.1 else x.2) = true) : ∃ k < 2, (ownStep (i, !i))^[k] x = (true, true) := by revert i x; decide

/-! ## 4. Every way of asking -/

/-- **a way of asking:** name how far the second strip is ahead, or ask one output of one strip and go on by what was found -/
inductive Ask where
  | name (d : Fin 4)
  | ask (s i : Bool) (next : Bool → Ask)

/-- what has been found of a strip: which output was asked first, what it showed, and what the other showed if that was asked too -/
abbrev Found : Type := Option (Bool × Bool × Option Bool)
/-- an occupant that has had one moment: `g` says how it stands to the reference, `d` how far the second strip is ahead -/
def stands (s : Bool) (d g : Fin 4) : Spot := When.place (if s then g else g + d)
/-- what was found first agrees with how it stood. What was found of the other output says nothing of how it stood, for since the first record the strip has been going to and fro -/
def agrees (s : Bool) (K : Found) (d g : Fin 4) : Prop := match K with
  | none => True
  | some (i, v, _) => shown i (stands s d g) = v
instance (s : Bool) (K : Found) (d g : Fin 4) : Decidable (agrees s K d g) := by unfold agrees; split <;> infer_instance

/-- the cases that are left, of sixteen: four ways to stand to the reference for each of the four `d` -/
def left (K : Bool → Found) : ℕ := (Finset.univ.filter fun c : Fin 4 × Fin 4 => agrees true (K true) c.1 c.2 ∧ agrees false (K false) c.1 c.2).card
def leftWith (K : Bool → Found) (d : Fin 4) : ℕ := (Finset.univ.filter fun g : Fin 4 => agrees true (K true) d g ∧ agrees false (K false) d g).card

/-- **how many of the cases left come out right.** A first question finds what stands there. The other output of a strip that has a record is found one way as often as the other. What has been recorded is found again -/
noncomputable def right : Ask → (Bool → Found) → ℝ
  | .name d, K => leftWith K d
  | .ask s i next, K => match K s with
    | none => right (next true) (Function.update K s (some (i, true, none))) + right (next false) (Function.update K s (some (i, false, none)))
    | some (j, v, none) => if i = j then right (next v) K else (right (next true) (Function.update K s (some (j, v, some true))) + right (next false) (Function.update K s (some (j, v, some false)))) / 2
    | some (j, v, some u) => if i = j then right (next v) K else right (next u) K

/-- only what was found first bears on the cases left -/
def firsts (K : Bool → Found) (s : Bool) : Option (Bool × Bool) := (K s).map fun t => (t.1, t.2.1)
def agrees' (s : Bool) (K : Option (Bool × Bool)) (d g : Fin 4) : Bool := match K with
  | none => true
  | some (i, v) => shown i (stands s d g) == v
theorem agrees_iff (s : Bool) (K : Found) (d g : Fin 4) : agrees s K d g ↔ agrees' s (K.map fun t => (t.1, t.2.1)) d g = true := by
  rcases K with _ | ⟨i, v, o⟩ <;> simp [agrees, agrees']

theorem half_of_what_is_left (K : Bool → Found) (d : Fin 4) : 2 * leftWith K d ≤ left K := by
  have h : ∀ (a b : Option (Bool × Bool)) (d : Fin 4), 2 * (Finset.univ.filter fun g : Fin 4 => agrees' true a d g = true ∧ agrees' false b d g = true).card ≤ (Finset.univ.filter fun c : Fin 4 × Fin 4 => agrees' true a c.1 c.2 = true ∧ agrees' false b c.1 c.2 = true).card := by decide
  simpa only [left, leftWith, agrees_iff] using h _ _ d

theorem parted (K : Bool → Found) (s i : Bool) (h : K s = none) : left (Function.update K s (some (i, true, none))) + left (Function.update K s (some (i, false, none))) = left K := by
  have t : ∀ (b : Option (Bool × Bool)) (i : Bool), ((Finset.univ.filter fun c : Fin 4 × Fin 4 => agrees' true (some (i, true)) c.1 c.2 = true ∧ agrees' false b c.1 c.2 = true).card + (Finset.univ.filter fun c : Fin 4 × Fin 4 => agrees' true (some (i, false)) c.1 c.2 = true ∧ agrees' false b c.1 c.2 = true).card = (Finset.univ.filter fun c : Fin 4 × Fin 4 => agrees' true none c.1 c.2 = true ∧ agrees' false b c.1 c.2 = true).card) ∧ ((Finset.univ.filter fun c : Fin 4 × Fin 4 => agrees' true b c.1 c.2 = true ∧ agrees' false (some (i, true)) c.1 c.2 = true).card + (Finset.univ.filter fun c : Fin 4 × Fin 4 => agrees' true b c.1 c.2 = true ∧ agrees' false (some (i, false)) c.1 c.2 = true).card = (Finset.univ.filter fun c : Fin 4 × Fin 4 => agrees' true b c.1 c.2 = true ∧ agrees' false none c.1 c.2 = true).card) := by decide
  cases s
  · simpa [left, agrees_iff, h] using (t ((K true).map fun t => (t.1, t.2.1)) i).2
  · simpa [left, agrees_iff, h] using (t ((K false).map fun t => (t.1, t.2.1)) i).1

theorem the_other_says_nothing (K : Bool → Found) (s : Bool) (j v u : Bool) (o : Option Bool) (h : K s = some (j, v, o)) : left (Function.update K s (some (j, v, some u))) = left K := by
  cases s <;> simp [left, agrees_iff, h]

theorem at_most (T : Ask) : ∀ K, right T K ≤ left K / 2 := by
  induction T with
  | name d => intro K; have := half_of_what_is_left K d; simp only [right]; rw [le_div_iff₀ two_pos]; exact_mod_cast (mul_comm _ _).trans_le this
  | ask s i next ih =>
    intro K; rw [right]
    rcases h : K s with _ | ⟨j, v, _ | u⟩
    · have p := parted K s i h
      have q : ((left (Function.update K s (some (i, true, none))) : ℕ) : ℝ) + left (Function.update K s (some (i, false, none))) = left K := by exact_mod_cast p
      have a := ih true (Function.update K s (some (i, true, none))); have b := ih false (Function.update K s (some (i, false, none)))
      simp only; linarith
    · simp only; split_ifs
      · exact ih v K
      · have a := ih true (Function.update K s (some (j, v, some true))); have b := ih false (Function.update K s (some (j, v, some false)))
        rw [the_other_says_nothing K s j v _ _ h] at a b; linarith
    · simp only; split_ifs
      · exact ih v K
      · exact ih u K

/-- **However it is asked, at most half comes out right.** Of sixteen cases alike, eight. The way of asking may be as long as is liked, and each question may go by all that was found before -/
theorem however_it_is_asked (T : Ask) : right T (fun _ => none) ≤ 8 := by
  have h := at_most T fun _ => none
  have l : left (fun _ => none) = 16 := by simp [left, agrees]
  rw [l] at h; norm_num at h; exact h

/-- and half can be reached: ask the first output of each. Alike, say level. Unlike, say opposite -/
theorem half_is_reached : right (.ask true true fun a => .ask false true fun b => .name (if a = b then 0 else 2)) (fun _ => none) = 8 := by
  have h : ∀ a b : Bool, ∀ d : Fin 4, d = (if a = b then 0 else 2) → (Finset.univ.filter fun g : Fin 4 => agrees' true (some (true, a)) d g = true ∧ agrees' false (some (true, b)) d g = true).card = 2 := by decide
  simp [right, leftWith, agrees_iff, h true true 0 rfl, h true false 2 rfl, h false true 2 rfl, h false false 0 rfl]; norm_num

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.own_step_does
#print axioms Minimal.Stages.Own.can_be_taken_back
#print axioms Minimal.Stages.Own.no_other_rule
#print axioms Minimal.Stages.Own.raw_goes_through_all
#print axioms Minimal.Stages.Own.held_for_nothing
#print axioms Minimal.Stages.Own.halved
#print axioms Minimal.Stages.Own.what_is_left_of_it
#print axioms Minimal.Stages.Own.always_to_the_full
#print axioms Minimal.Stages.Own.however_it_is_asked
#print axioms Minimal.Stages.Own.half_is_reached

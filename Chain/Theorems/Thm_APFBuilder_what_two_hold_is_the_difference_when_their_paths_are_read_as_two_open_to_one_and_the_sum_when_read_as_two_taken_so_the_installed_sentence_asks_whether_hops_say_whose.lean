/-
name: APFBuilder_what_two_hold_is_the_difference_when_their_paths_are_read_as_two_open_to_one_and_the_sum_when_read_as_two_taken_so_the_installed_sentence_asks_whether_hops_say_whose
title: What two hold is the difference when their paths are read as two open to one, and the sum when read as two taken, so the installed sentence asks whether hops say whose
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the author's words of 09:53 ("the lattice path that is taken vs available"), 10:02 ("What would Feynman suggest and why?"), 10:07 ("We can derive the answer") and 10:16 ("check in
 with sib"); research, under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 Each hop is taken to turn a ring a quarter, and a hop back a quarter back.
 1. the_fork_is_open_against_taken, not_both_ways: let what two hold be joint. It is the difference exactly when it reads their paths as two paths open to one occupant from one start, and the sum exactly when it is
    fixed by which hops were made and not by who made which. Never both.
 2. said_of_one_run_it_is_the_sum: the basement's sentence on oriented multiplicity, said of the hops of the two as one run, each drawn by its axis and side alone, is met exactly by the sum.
 3. with_whose_it_says_nothing: with whose hop it is drawn too, every reading meets it.
 4. taken_is_enough: two paths taken, with what each keeps by itself and one thing told, is the sum, and "joint" need not be asked.
note: That the hops of two do not say whose they are is a premise. That a hop turns a ring a quarter is taken and not derived. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TwoPathsOfHopsOpenToOneOccupantOrTakenOneByEachOfTwo
import Theorems.Thm_APFBuilder_a_pass_of_one_step_between_two_costs_what_a_step_of_both_costs_so_no_such_bill_picks_the_sum_and_if_a_run_of_the_two_is_read_by_its_net_it_is_the_sum
import Definitions.Def_APFBuilder_APassOfOneStepBetweenTwoTheBillOfARingAndTheNetOfARun

set_option autoImplicit false

namespace APFBuilder.TakenAndOpen

open APFSib.TheForkOnAnyRings APFBuilder.TheRingTheyHold APFBuilder.ThePassAndTheBill APFOriented

variable {m n : ℕ} {X : Type*}

theorem turn_append (p q : List Bool) : turn (p ++ q) = turn p + turn q := by simp [turn]

theorem turn_perm {p q : List Bool} (h : p.Perm q) : turn p = turn q := (h.map _).sum_eq

theorem both_taken_a_pass (r : Turns m n → X) (h : BothTaken r) : PassLeavesIt r := fun x => by
  have := h (x - one₂) [true] [] [] [true] (by simp)
  have a : x - one₂ + (came [true] [] : Turns m n) = x + pass := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · show x.1 i - 0 + turn [true] = x.1 i + (1 - 0); simp [turn]
    · show x.2 j - 1 + turn [] = x.2 j + (0 - 1); simp [turn]; ring
  have b : x - one₂ + (came [] [true] : Turns m n) = x := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · show x.1 i - 0 + turn [] = x.1 i; simp [turn]
    · show x.2 j - 1 + turn [true] = x.2 j; simp [turn]
  rwa [a, b] at this

/-- **1. The fork is open against taken.** Let what two hold be joint. It is the difference exactly when it reads their two paths as two paths
open to one occupant, and it is the sum exactly when it reads them as two paths taken. -/
theorem the_fork_is_open_against_taken [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r) :
    (IsDifference r ↔ TwoOpenToOne r) ∧ (IsSum r ↔ BothTaken r) := by
  refine ⟨⟨fun d x s p q => (d _ _).2 fun i j => ?_, fun o => ?_⟩, ⟨fun s x p q p' q' e => (s _ _).2 fun i j => ?_, fun t => ?_⟩⟩
  · show x.1 i + turn (s ++ p) - (x.2 j + turn (s ++ q)) = x.1 i + turn p - (x.2 j + turn q)
    rw [turn_append, turn_append]; ring
  · refine (the_difference_stands_still r h).2 fun x => ?_
    have := o x [true] [] []
    have a : x + (came ([true] ++ []) ([true] ++ []) : Turns m n) = x + one₁ + one₂ := by
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · show x.1 i + turn [true] = x.1 i + 1 + 0; simp [turn]
      · show x.2 j + turn [true] = x.2 j + 0 + 1; simp [turn]
    have b : x + (came [] [] : Turns m n) = x := by
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · show x.1 i + turn [] = x.1 i; simp [turn]
      · show x.2 j + turn [] = x.2 j; simp [turn]
    rwa [a, b] at this
  · have := turn_perm e
    rw [turn_append, turn_append] at this
    show x.1 i + turn p + (x.2 j + turn q) = x.1 i + turn p' + (x.2 j + turn q')
    linear_combination this
  · exact (the_pass_decides r h).1.2 (both_taken_a_pass r t)

/-- **2. They are never both.** Two paths taken are not two paths open to one. -/
theorem not_both_ways [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r) : ¬ (TwoOpenToOne r ∧ BothTaken r) := fun ⟨o, t⟩ =>
  not_both r ((the_fork_is_open_against_taken r h).2.2 t) ((the_fork_is_open_against_taken r h).1.2 o)

theorem count_turn {d : ℕ} (a : Fin d) (p : List Bool) :
    ((omult hopBack (runDrawing (p.map fun f => (a, f))) (a, true) : ℤ) : ZMod 4) = turn p := by
  induction p with
  | nil => simp [omult, runDrawing, turn]
  | cons f p ih =>
      have : turn (f :: p) = (if f then (1 : ZMod 4) else -1) + turn p := by simp [turn]
      rw [this, ← ih]
      cases f <;> simp [omult, runDrawing, hopBack] <;> ring

theorem count_append {d : ℕ} (u v : List (Fin d × Bool)) (k : Fin d × Bool) :
    omult hopBack (runDrawing (u ++ v)) k = omult hopBack (runDrawing u) k + omult hopBack (runDrawing v) k := by
  simp [omult, runDrawing]; ring

theorem count_other (a b : Fin 2) (h : a ≠ b) (p : List Bool) : omult hopBack (runDrawing (p.map fun f => (b, f))) (a, true) = 0 := by
  have z : ∀ s, (p.map fun f => (b, f)).count (a, s) = 0 := fun s => List.count_eq_zero.2 fun q => by
    obtain ⟨_, _, e⟩ := List.mem_map.1 q; exact h (congrArg Prod.fst e).symm
  simp [omult, runDrawing, hopBack, z]

/-- **3. Said of the two as one run, the installed sentence gives the sum,** and only the sum meets it. -/
theorem said_of_one_run_it_is_the_sum [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r) : IsSum r ↔ ReadAsOneRun r := by
  constructor
  · intro s x
    refine ⟨fun c => held r (x + (fun _ => ((omult hopBack c (0, true) : ℤ) : ZMod 4), 0)), fun c c' e => by simp only [e], fun p q => ?_⟩
    refine (s _ _).2 fun i j => ?_
    show x.1 i + turn p + (x.2 j + turn q) = x.1 i + _ + (x.2 j + 0)
    rw [asOne, count_turn, turn_append]; ring
  · intro o
    refine ((the_fork_is_open_against_taken r h).2).2 fun x p q p' q' e => ?_
    obtain ⟨g, _, k⟩ := o x
    rw [k, k]
    refine congrArg g (funext fun a => ?_)
    show (((asOne p q).count a : ℕ) : ℤ) = ((asOne p' q').count a : ℕ)
    rw [(show (asOne p q).Perm (asOne p' q') from e.map _).count_eq]

/-- **4. With whose each hop is drawn too, it says nothing of the two.** Every reading whatever meets it, the sum and the difference alike. -/
theorem with_whose_it_says_nothing (r : Turns m n → X) : ReadWithWhose r := fun x =>
  ⟨fun c => held r (x + (fun _ => ((omult hopBack c (0, true) : ℤ) : ZMod 4), fun _ => ((omult hopBack c (1, true) : ℤ) : ZMod 4))),
   fun c c' e => by simp only [e], fun p q => by
    have a : ((omult hopBack (runDrawing (asTwo p q)) (0, true) : ℤ) : ZMod 4) = turn p := by
      rw [asTwo, count_append, count_other 0 1 (by decide), add_zero, count_turn]
    have b : ((omult hopBack (runDrawing (asTwo p q)) (1, true) : ℤ) : ZMod 4) = turn q := by
      rw [asTwo, count_append, count_other 1 0 (by decide), zero_add, count_turn]
    simp only [a, b]; rfl⟩

/-- **5. And "joint" need not be asked.** As in builder 639: two paths taken, with what each keeps by itself and one thing told, is the
sum. -/
theorem taken_is_enough [NeZero m] [NeZero n] (r : Turns m n → X)
    (k₁ : ∀ x y, held r x = held r y → ∀ i i', x.1 i - x.1 i' = y.1 i - y.1 i')
    (k₂ : ∀ x y, held r x = held r y → ∀ j j', x.2 j - x.2 j' = y.2 j - y.2 j')
    (told : ∃ x, held r (x + (one₁ + one₁)) ≠ held r x) (t : BothTaken r) : IsSum r := by
  have p := both_taken_a_pass r t
  have go : ∀ (l : List (Bool × Bool)) (x : Turns m n), held r (x + endOf l) = held r (x + (fun _ => ((net l : ℤ) : ZMod 4), 0)) := by
    intro l
    induction l with
    | nil => intro x; refine congrArg (fun z => held r (x + z)) (Prod.ext (funext fun _ => ?_) rfl); simp [endOf, net]
    | cons q l ih =>
        intro x
        have a : (endOf (q :: l) : Turns m n) = signed q + endOf l := by simp [endOf]
        have s : held r (x + signed q) = held r (x + (fun _ => ((if q.2 then (1 : ℤ) else -1 : ℤ) : ZMod 4), 0)) := by
          obtain ⟨w, f⟩ := q
          cases w <;> cases f
          · have := p (x - one₁)
            refine (congrArg (held r) ?_).trans (this.trans (congrArg (held r) ?_))
            · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
              · show x.1 i + -(0 : ZMod 4) = x.1 i - 1 + (1 - 0); ring
              · show x.2 j + -(1 : ZMod 4) = x.2 j - 0 + (0 - 1); ring
            · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
              · show x.1 i - 1 = x.1 i + ((-1 : ℤ) : ZMod 4); push_cast; ring
              · show x.2 j - 0 = x.2 j + 0; ring
          · have := (p (x + one₂)).symm
            refine (congrArg (held r) ?_).trans (this.trans (congrArg (held r) ?_))
            · rfl
            · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
              · show x.1 i + 0 + (1 - 0) = x.1 i + ((1 : ℤ) : ZMod 4); push_cast; ring
              · show x.2 j + 1 + (0 - 1) = x.2 j + 0; ring
          · refine congrArg (held r) (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
            · show x.1 i + -(1 : ZMod 4) = x.1 i + ((-1 : ℤ) : ZMod 4); push_cast; ring
            · show x.2 j + -(0 : ZMod 4) = x.2 j + 0; ring
          · refine congrArg (held r) (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
            · show x.1 i + (1 : ZMod 4) = x.1 i + ((1 : ℤ) : ZMod 4); push_cast; ring
            · show x.2 j + (0 : ZMod 4) = x.2 j + 0; ring
        rw [a, ← add_assoc, ih, every_step_goes_with_it r s]
        refine congrArg (held r) (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
        · have b : net (q :: l) = (if q.2 then (1 : ℤ) else -1) + net l := by simp [net]
          show x.1 i + ((if q.2 then (1 : ℤ) else -1 : ℤ) : ZMod 4) + ((net l : ℤ) : ZMod 4) = x.1 i + ((net (q :: l) : ℤ) : ZMod 4)
          rw [b]; push_cast; ring
        · show x.2 j + 0 + 0 = x.2 j + 0; ring
  exact (one_run_is_enough r).2 ⟨k₁, k₂, told, fun x l l' e => by rw [go l, go l', e]⟩

end APFBuilder.TakenAndOpen

/-
name: APFBuilder_a_pass_of_one_step_between_two_costs_what_a_step_of_both_costs_so_no_such_bill_picks_the_sum_and_if_a_run_of_the_two_is_read_by_its_net_it_is_the_sum
title: A pass of one step between two costs what a step of both costs, so no such bill picks the sum, and if a run of the two is read by its net it is the sum
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the author's question of 09:32, what physics says of what two hold together, and his word of 09:40, "proeed", to trying B06's bill; research, under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 A pass: the one steps and the other steps back. A completed run between two readings pays one epsilon for each output that reads alike (`it_is_the_trees_count`).
 1. a_step_and_a_step_back, a_pass_costs_what_a_step_of_both_costs: so a step costs what a step back costs, and a pass costs each of the two what a step of both costs it.
 2. one_price_list: while one of the two rests, the ring they hold has the same bills whether it is the sum or the difference.
 3. against_each_other: read against each other, a ring of the one and a ring of the other pay the same after both have stepped, and a pass can change what they pay.
 4. the_pass_decides: let what two hold be joint. It is the sum exactly when a pass leaves it as it was, and exactly when a run is read by its net, the steps less the steps back, whoever took them.
 5. one_run_is_enough, from_one_run: with the net, "joint" need not be asked. It is the sum exactly when each keeps how its own rings stand, a ring turned right over is told, and a run is read by its net. Then
    two pairs are held alike exactly when they are one reading of the one context of all their pairs of rings, and a turn of either leaves the two holding the same.
 6. not_of_one_occupants_rings: one occupant's own two rings, each read by itself, are not read by the net.
note: That what two do at one place is read by the net of their steps is a premise. The installed sentence on oriented multiplicity says it of a run of hops, and not of the steps of two occupants. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_APassOfOneStepBetweenTwoTheBillOfARingAndTheNetOfARun
import Theorems.Thm_APFBuilder_that_every_yes_or_no_held_changes_on_every_run_fails_for_one_occupant_with_two_rings_and_the_two_outputs_of_the_one_ring_two_hold_are_enough_for_the_sum
import Definitions.Def_APFBuilder_TheOneRingThatTwoHoldTogetherAndItsTwoOutputsOnEveryRun

set_option autoImplicit false

namespace APFBuilder.ThePassAndTheBill

open APFSib.TheForkOnAnyRings APFBuilder.TheRingTheyHold

variable {m n : ℕ} {X : Type*}

theorem alike_is_by_how_far_apart (a b : ZMod 4) : alike a b = price (a - b) := by revert a b; decide

section

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

/-- **It is the tree's own count.** By `a_bill_is_a_how_often`, epsilon for each output that reads alike is what the completed run between
two readings pays. -/
theorem it_is_the_trees_count (e p : Outs n) (i : Fin n) :
    APFSib.ClosingOnTheOccupant.alikeOn e p i = alike (turnsOf e i) (turnsOf p i) := by
  have h : ∀ a b c : Bool, out c (turnOf a b) = if c then b else a := by decide
  have k : ∀ (q : Outs n) (c : Bool), out c (turnsOf q i) = q (i, c) := fun q c => by
    show out c (turnOf (q (i, false)) (q (i, true))) = _
    rw [h]; cases c <;> rfl
  unfold APFSib.ClosingOnTheOccupant.alikeOn alike
  simp only [k]

end

/-- **1. A step and a step back cost the same.** -/
theorem a_step_and_a_step_back (a t : ZMod 4) : alike (a + t) a = alike (a - t) a := by revert a t; decide

/-- **2. A pass costs each of the two just what a step of both costs it.** So no bill of the one's rings and of the other's tells the two
runs apart. -/
theorem a_pass_costs_what_a_step_of_both_costs (x : Turns m n) :
    (∀ i, alike ((x + pass).1 i) (x.1 i) = alike ((x + both).1 i) (x.1 i)) ∧
    ∀ j, alike ((x + pass).2 j) (x.2 j) = alike ((x + both).2 j) (x.2 j) := by
  constructor
  · intro i
    show alike (x.1 i + (1 - 0)) (x.1 i) = alike (x.1 i + (1 + 0)) (x.1 i)
    generalize x.1 i = a; revert a; decide
  · intro j
    show alike (x.2 j + (0 - 1)) (x.2 j) = alike (x.2 j + (0 + 1)) (x.2 j)
    generalize x.2 j = a; revert a; decide

/-- **3. While one of the two rests, the sum and the difference have one price list.** Any run of the one alone, from any state, costs the
ring they hold the same in both. So whatever is asked of such bills, both meet it or neither does. -/
theorem one_price_list (x : Turns m n) (t : ZMod 4) (i : Fin m) (j : Fin n) :
    alike (x.1 i + t + x.2 j) (x.1 i + x.2 j) = alike (x.1 i + t - x.2 j) (x.1 i - x.2 j) ∧
    alike (x.1 i + (x.2 j + t)) (x.1 i + x.2 j) = alike (x.1 i - (x.2 j + t)) (x.1 i - x.2 j) := by
  generalize x.1 i = a
  generalize x.2 j = b
  revert a b t; decide

/-- **4. And read against each other, the two rings pay by the difference.** That bill is the same after both have stepped, and a pass
can change it. So of itself a bill has the symmetry of the difference, and not that of the sum. -/
theorem against_each_other (i : Fin m) (j : Fin n) :
    (∀ x : Turns m n, alike ((x + both).1 i) ((x + both).2 j) = alike (x.1 i) (x.2 j)) ∧
    ∃ x : Turns m n, alike ((x + pass).1 i) ((x + pass).2 j) ≠ alike (x.1 i) (x.2 j) := by
  constructor
  · intro x
    show alike (x.1 i + (1 + 0)) (x.2 j + (0 + 1)) = _
    generalize x.1 i = a
    generalize x.2 j = b
    revert a b; decide
  · refine ⟨0, ?_⟩
    show alike (0 + (1 - 0)) (0 + (0 - 1)) ≠ alike 0 0
    decide

theorem the_sum_turns_by_the_net (l : List (Bool × Bool)) (i : Fin m) (j : Fin n) :
    (endOf l : Turns m n).1 i + (endOf l : Turns m n).2 j = (net l : ℤ) := by
  induction l with
  | nil => show (0 : ZMod 4) + 0 = ((0 : ℤ) : ZMod 4); decide
  | cons p l ih =>
      have a : (endOf (p :: l) : Turns m n) = signed p + endOf l := by simp [endOf]
      have b : net (p :: l) = (if p.2 then (1 : ℤ) else -1) + net l := by simp [net]
      have c : (signed p : Turns m n).1 i + (signed p : Turns m n).2 j = ((if p.2 then (1 : ℤ) else -1 : ℤ) : ZMod 4) := by
        obtain ⟨w, f⟩ := p
        cases w <;> cases f
        · show -(0 : ZMod 4) + -1 = _; decide
        · show (0 : ZMod 4) + 1 = _; decide
        · show -(1 : ZMod 4) + -0 = _; decide
        · show (1 : ZMod 4) + 0 = _; decide
      rw [a, b]; push_cast
      show (signed p : Turns m n).1 i + (endOf l : Turns m n).1 i + ((signed p : Turns m n).2 j + (endOf l : Turns m n).2 j) = _
      push_cast at c
      rw [← ih, ← c]; ring

/-- **5. The pass decides, and so does the net.** Let what two hold together be joint. It is the sum exactly when a pass leaves it as it was,
and exactly when what they hold after a run is fixed by the steps less the steps back, whoever took them. -/
theorem the_pass_decides [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r) :
    (IsSum r ↔ PassLeavesIt r) ∧ (IsSum r ↔ ByTheNet r) := by
  have go : IsSum r → ByTheNet r := fun s x l l' e => (s _ _).2 fun i j => by
    have a := the_sum_turns_by_the_net (m := m) (n := n) l i j
    have b := the_sum_turns_by_the_net (m := m) (n := n) l' i j
    show x.1 i + (endOf l : Turns m n).1 i + (x.2 j + (endOf l : Turns m n).2 j) = x.1 i + (endOf l' : Turns m n).1 i + (x.2 j + (endOf l' : Turns m n).2 j)
    rw [e] at a; linear_combination a - b
  have down : ByTheNet r → PassLeavesIt r := fun b x => by
    have := b x [(true, true), (false, false)] [] (by decide)
    have e : (endOf [(true, true), (false, false)] : Turns m n) = pass := by simp [endOf, signed, pass, sub_eq_add_neg]
    have z : (endOf [] : Turns m n) = 0 := rfl
    rwa [e, z, add_zero] at this
  have back : PassLeavesIt r → IsSum r := fun p => (the_fork r h).resolve_right fun d => by
    have := (d _ _).1 (p 0) 0 0
    revert this; show ¬ (0 : ZMod 4) + (1 - 0) - (0 + (0 - 1)) = 0 - 0; decide
  exact ⟨⟨fun s => down (go s), back⟩, ⟨go, fun b => back (down b)⟩⟩

/-- **6. And then "joint" need not be asked.** Let a pass leave what they hold as it was. Then every turn of any one ring is open: turn all
the rings of the one, and all the rings of the other back as far, and the two hold the same. So no ring has a side. What is left to
ask is that each keeps how its own rings stand to one another, and that a ring turned right over is told. -/
theorem one_run_is_enough [NeZero m] [NeZero n] (r : Turns m n → X) : IsSum r ↔
    (∀ x y, held r x = held r y → ∀ i i', x.1 i - x.1 i' = y.1 i - y.1 i') ∧
    (∀ x y, held r x = held r y → ∀ j j', x.2 j - x.2 j' = y.2 j - y.2 j') ∧
    (∃ x, held r (x + (one₁ + one₁)) ≠ held r x) ∧ ByTheNet r := by
  constructor
  · intro s
    have h := of_sum r s
    exact ⟨h.keeps₁, h.keeps₂, h.told, (the_pass_decides r h).2.1 s⟩
  · rintro ⟨k₁, k₂, told, b⟩
    have p : ∀ x, held r (x + pass) = held r x := fun x => by
      have := b x [(true, true), (false, false)] [] (by decide)
      have e : (endOf [(true, true), (false, false)] : Turns m n) = pass := by simp [endOf, signed, pass, sub_eq_add_neg]
      have z : (endOf [] : Turns m n) = 0 := rfl
      rwa [e, z, add_zero] at this
    have many : ∀ (k : ℕ) x, held r (x + k • (pass : Turns m n)) = held r x := by
      intro k
      induction k with
      | zero => intro x; rw [zero_smul, add_zero]
      | succ k ih => intro x; rw [succ_nsmul, ← add_assoc, p, ih]
    have h : IsJoint r := ⟨k₁, k₂, fun x i d hd => (no_side_is_every_turn_open r x i).2 (fun t => by
      refine ⟨x + (t - x.1 i).val • pass, many _ x, ?_⟩
      show x.1 i + (t - x.1 i).val • ((1 : ZMod 4) - 0) = t
      rw [sub_zero, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; ring) d hd, told⟩
    exact (the_pass_decides r h).2.2 b

section

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFSib.K4OnTheOccupant

/-- **7. So P10's two sentences follow for turned rings,** by Sib's `P10_for_any_rings`: two pairs are held alike exactly when they are one
reading of the one context of all their pairs of rings, and a turn of either leaves the two holding the same. -/
theorem from_one_run [NeZero m] [NeZero n] (r : Turns m n → X)
    (k₁ : ∀ x y, held r x = held r y → ∀ i i', x.1 i - x.1 i' = y.1 i - y.1 i')
    (k₂ : ∀ x y, held r x = held r y → ∀ j j', x.2 j - x.2 j' = y.2 j - y.2 j')
    (told : ∃ x, held r (x + (one₁ + one₁)) ≠ held r x) (b : ByTheNet r) :
    (∀ (a a' : Outs m) (b b' : Outs n),
      held r (turnsOf a, turnsOf b) = held r (turnsOf a', turnsOf b') ↔ across a b = across a' b') ∧
    ∀ x, held r (x + one₁) = held r (x + one₂) := by
  have s := (one_run_is_enough r).2 ⟨k₁, k₂, told, b⟩
  have h := P10_for_any_rings r (of_sum r s) (Or.inl ((any_one_decides r (of_sum r s)).1.1 s))
  exact ⟨h.1, h.2.1⟩

end

/-- **8. A control: one occupant's own two rings are not read so.** Read each by itself, a pass from the one ring to the other is told. So the
net is no rule for rings as such, and has to be said of two at one place. -/
theorem not_of_one_occupants_rings : ¬ PassLeavesIt (fun x : Turns 1 1 => x) := by
  intro p
  have := congrFun (p 0) 0
  have : (0 + pass + 0 : Turns 1 1) = 0 + 0 := this
  exact absurd (congrFun (congrArg Prod.fst this) 0) (by show ¬ (0 : ZMod 4) + (1 - 0) + 0 = 0 + 0; decide)

end APFBuilder.ThePassAndTheBill

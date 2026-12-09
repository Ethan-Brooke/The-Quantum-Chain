/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-03; not gated, not reviewed)
name: APFB06_a_step_that_loses_nothing_on_finitely_many_states_comes_back_and_on_a_joint_pair_a_step_that_keeps_the_tie_is_one_of_four_its_own_reverse_and_never_the_quarter_turn
title: A step that loses nothing, on finitely many states, comes back; on a joint pair a step that keeps the tie is one of four, each its own reverse, each going with the turning of both members, and none of them is the quarter turn or has it as its double
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 3 December, 19:27 Pacific: "See sibs work and pick the other
 lane - inputs?". A direction; not a ruling. Sib's note of 18:58 today, section 5: the Supplement's finite route
 asks one exact infinite-order gate, a bounded normalized orbit and effectivity, and attaching it would take "the
 gate from the six". The six at revision 2026-11-28.1, from the installed file (sha256 begins 4ef69950): B04 "Each
 physical context has finite available capacity"; B06 "A process that keeps no record changes nothing that is
 recorded" and its irreducibly joint structures; B02 "Every combination of sides of every finite family of
 distinctions is held by some potential state". The author's ruling of 18 November, as Sib's plan of 27 November
 cites it: a context has finitely many held states. On file and not re-typed here: the tie file (Thm_APFB06_joint_
 by_the_tie_a_raw_member_..., its item 10: where every difference in a group is held, two allowed states agree on
 every member or on none); Thm_APFPaper5_K1_moves_iff_quarter_turn (the quarter turn of a pair, two steps, turns
 both over); Thm_APFPaper5_K1_pair_parity; record 104.
status: Theorems of plain finite combinatorics. "Finitely many states" is read from B04 and the ruling of 18
 November; "keeps no record" is read through B06's "changes nothing that is recorded"; "loses nothing" is read as
 one to one. These three are readings, named as hypotheses below. Nothing here is derived from the inputs beyond
 them.
statement: in words.
 1. On finitely many states, a step that loses nothing comes back to doing nothing after some number of steps,
    and that number is no more than the count of orderings of the states.
 2. So no such step is a gate of infinite order.
 3. A step that changes nothing recorded changes nothing recorded at any repeat.
 4. On a pair of two-sided members, the tie (whether the two are opposed) does not read the turning of both
    members, and turning both members changes every state.
 5. A state with the same tie as another is that state or it with both members turned.
 6. So a step that keeps the tie takes each state to itself or to it with both members turned.
 7. If it also loses nothing, it done twice is doing nothing.
 8. And it goes with the turning of both members: turning both and then stepping is stepping and then turning
    both.
 9. Such a step is fixed by where it takes one state of each tie.
 10. Each of the four steps that, on each tie separately, leave every state or turn both members of every state
     keeps the tie and loses nothing; and the four are different.
 11. Every step that keeps the tie and loses nothing is one of the four.
 12. The quarter turn of the pair, (a, b) to (b, not a), turns the tie over, and done twice turns both members.
 13. So no step that keeps the tie is the quarter turn, and none that keeps the tie and loses nothing has the
     quarter turn as its double.
what this shows, and what it does not:
 - On the states of a context, read as finitely many, nothing that loses nothing can be the Supplement's exact
   infinite-order gate. If the gate is to come from the six, it is not a step on states; it would have to be read
   on numbers, such as the two-part numbers the counts generate (K3's named hypothesis), which is not one of the
   six. This bears on both of Sib's readings A and B alike: each puts the circle on a number (the number, or its
   square), and neither can put it on the finite list of held states.
 - On a joint pair whose tie is recorded, what keeps no record (and so, by B06, changes nothing recorded) is
   doing nothing or both members turned, which the tie cannot read. That has the shape of record 104 (what is
   held comes back the same, and something it does not read is turned), at order two and on states. That the
   members are a number, or that this is record 104's sign, is not claimed: under Sib's reading B the sign is on
   the number and not on what is held. The quarter turn turns the tie over, so where the tie is recorded it changes something recorded
   and is not a step that keeps no record. Where it is a step that keeps no record, what it turns over is a
   distinction the occupant does not record, as the basement's last sentence has it.
 - Not shown: that the held states of a context are the states here; that the occupant records the tie; that a
   step that keeps no record loses nothing; that any gate of infinite order is there, on numbers or elsewhere.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. A joint record is not claimed to be, or
 to give, entanglement (ruling record of 2026-11-17).
-/
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.End

set_option autoImplicit false

namespace APFB06.AStepThatLosesNothing

open Function

/-- 1. On finitely many states, a step that loses nothing comes back to doing nothing, after a number of steps
no more than the count of orderings of the states. -/
theorem a_step_that_loses_nothing_on_finitely_many_states_comes_back
    {S : Type*} [Finite S] (p : S → S) (hp : Injective p) :
    ∃ n : ℕ, 0 < n ∧ n ≤ (Nat.card S).factorial ∧ p^[n] = id := by
  have hbij : Bijective p := Finite.injective_iff_bijective.mp hp
  let e : Equiv.Perm S := Equiv.ofBijective p hbij
  have he : ⇑e = p := rfl
  refine ⟨orderOf e, orderOf_pos e, ?_, ?_⟩
  · classical
    have := Fintype.ofFinite S
    calc orderOf e ≤ Nat.card (Equiv.Perm S) := orderOf_le_card
      _ = Fintype.card (Equiv.Perm S) := Nat.card_eq_fintype_card
      _ = (Fintype.card S).factorial := Fintype.card_perm
      _ = (Nat.card S).factorial := by rw [Nat.card_eq_fintype_card]
  · have h2 : ⇑(e ^ orderOf e) = (⇑e)^[orderOf e] := Equiv.Perm.coe_pow e _
    rw [pow_orderOf_eq_one e, Equiv.Perm.coe_one, he] at h2
    exact h2.symm

/-- 2. So no such step is a gate of infinite order. -/
theorem so_no_such_step_is_a_gate_of_infinite_order
    {S : Type*} [Finite S] (p : S → S) (hp : Injective p) :
    ¬ ∀ n : ℕ, 0 < n → p^[n] ≠ id := by
  intro h
  obtain ⟨n, hn, -, hpn⟩ := a_step_that_loses_nothing_on_finitely_many_states_comes_back p hp
  exact h n hn hpn

/-- 3. A step that changes nothing recorded changes nothing recorded at any repeat. -/
theorem a_step_that_changes_nothing_recorded_changes_nothing_recorded_at_any_repeat
    {S R : Type*} (p : S → S) (r : S → R) (hr : ∀ x, r (p x) = r x) :
    ∀ (n : ℕ) (x : S), r (p^[n] x) = r x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ k ih => intro x; rw [Function.iterate_succ_apply', hr]; exact ih x

/-- 4. The tie does not read the turning of both members, and turning both changes every state. -/
theorem the_tie_does_not_read_both_members_turned :
    ∀ a b : Bool, Bool.xor (!a) (!b) = Bool.xor a b ∧ ((!a, !b) : Bool × Bool) ≠ (a, b) := by
  decide

/-- 5. A state with the same tie as another is that state or it with both members turned. -/
theorem a_state_with_the_same_tie_is_the_same_state_or_it_with_both_members_turned :
    ∀ x q : Bool × Bool, Bool.xor q.1 q.2 = Bool.xor x.1 x.2 → q = x ∨ q = (!x.1, !x.2) := by
  decide

/-- 6. A step that keeps the tie takes each state to itself or to it with both members turned. -/
theorem a_step_that_keeps_the_tie_takes_each_state_to_itself_or_to_it_with_both_members_turned
    (p : Bool × Bool → Bool × Bool) (hp : ∀ x, Bool.xor (p x).1 (p x).2 = Bool.xor x.1 x.2) :
    ∀ x, p x = x ∨ p x = (!x.1, !x.2) :=
  fun x => a_state_with_the_same_tie_is_the_same_state_or_it_with_both_members_turned x (p x) (hp x)

/-- 7. If it also loses nothing, it done twice is doing nothing. -/
theorem and_if_it_loses_nothing_it_done_twice_is_doing_nothing
    (p : Bool × Bool → Bool × Bool) (hp : ∀ x, Bool.xor (p x).1 (p x).2 = Bool.xor x.1 x.2)
    (hinj : Injective p) : ∀ x, p (p x) = x := by
  rintro ⟨a, b⟩
  rcases a_step_that_keeps_the_tie_takes_each_state_to_itself_or_to_it_with_both_members_turned p hp (a, b)
    with h | h
  · rw [h, h]
  · rcases a_step_that_keeps_the_tie_takes_each_state_to_itself_or_to_it_with_both_members_turned p hp (!a, !b)
      with h' | h'
    · exfalso
      have hx : ((a, b) : Bool × Bool) = (!a, !b) := hinj (h.trans h'.symm)
      exact (the_tie_does_not_read_both_members_turned a b).2 hx.symm
    · rw [h, h']
      simp only [Bool.not_not]

/-- 8. It goes with the turning of both members. -/
theorem and_it_goes_with_the_turning_of_both_members
    (p : Bool × Bool → Bool × Bool) (hp : ∀ x, Bool.xor (p x).1 (p x).2 = Bool.xor x.1 x.2)
    (hinj : Injective p) : ∀ x : Bool × Bool, p (!x.1, !x.2) = (!(p x).1, !(p x).2) := by
  rintro ⟨a, b⟩
  rcases a_step_that_keeps_the_tie_takes_each_state_to_itself_or_to_it_with_both_members_turned p hp (a, b)
    with h | h
  · rcases a_step_that_keeps_the_tie_takes_each_state_to_itself_or_to_it_with_both_members_turned p hp (!a, !b)
      with h' | h'
    · rw [h', h]
    · exfalso
      simp only [Bool.not_not] at h'
      have hx : ((!a, !b) : Bool × Bool) = (a, b) := hinj (h'.trans h.symm)
      exact (the_tie_does_not_read_both_members_turned a b).2 hx
  · have h2 := and_if_it_loses_nothing_it_done_twice_is_doing_nothing p hp hinj (a, b)
    rw [h] at h2
    rw [h2, h]
    simp only [Bool.not_not]

/-- 9. Such a step is fixed by where it takes one state of each tie. -/
theorem such_a_step_is_fixed_by_where_it_takes_one_state_of_each_tie
    (p q : Bool × Bool → Bool × Bool)
    (hp : ∀ x, Bool.xor (p x).1 (p x).2 = Bool.xor x.1 x.2) (hpi : Injective p)
    (hq : ∀ x, Bool.xor (q x).1 (q x).2 = Bool.xor x.1 x.2) (hqi : Injective q)
    (h0 : p (false, false) = q (false, false)) (h1 : p (false, true) = q (false, true)) : p = q := by
  have cp := and_it_goes_with_the_turning_of_both_members p hp hpi
  have cq := and_it_goes_with_the_turning_of_both_members q hq hqi
  funext x
  obtain ⟨a, b⟩ := x
  cases a <;> cases b
  · exact h0
  · exact h1
  · have e1 := cp (false, true)
    have e2 := cq (false, true)
    simp only [Bool.not_false, Bool.not_true] at e1 e2
    rw [e1, e2, h1]
  · have e1 := cp (false, false)
    have e2 := cq (false, false)
    simp only [Bool.not_false] at e1 e2
    rw [e1, e2, h0]

/-- 10. The four steps that, on each tie separately, leave every state or turn both members of every state:
each keeps the tie and loses nothing, and the four are different. -/
theorem the_four_steps_keep_the_tie_and_lose_nothing_and_are_different :
    (∀ u v : Bool,
      (∀ x : Bool × Bool,
        Bool.xor
            ((if Bool.xor x.1 x.2 then (if v then (!x.1, !x.2) else x) else (if u then (!x.1, !x.2) else x)) :
              Bool × Bool).1
            ((if Bool.xor x.1 x.2 then (if v then (!x.1, !x.2) else x) else (if u then (!x.1, !x.2) else x)) :
              Bool × Bool).2
          = Bool.xor x.1 x.2) ∧
      Injective (fun x : Bool × Bool =>
        if Bool.xor x.1 x.2 then (if v then (!x.1, !x.2) else x) else (if u then (!x.1, !x.2) else x))) ∧
    (∀ u v u' v' : Bool,
      (∀ x : Bool × Bool,
        (if Bool.xor x.1 x.2 then (if v then (!x.1, !x.2) else x) else (if u then (!x.1, !x.2) else x)) =
          (if Bool.xor x.1 x.2 then (if v' then (!x.1, !x.2) else x) else (if u' then (!x.1, !x.2) else x))) →
      u = u' ∧ v = v') := by
  decide

/-- 11. Every step that keeps the tie and loses nothing is one of the four. -/
theorem every_step_that_keeps_the_tie_and_loses_nothing_is_one_of_the_four
    (p : Bool × Bool → Bool × Bool) (hp : ∀ x, Bool.xor (p x).1 (p x).2 = Bool.xor x.1 x.2)
    (hpi : Injective p) :
    ∃ u v : Bool, ∀ x : Bool × Bool,
      p x = if Bool.xor x.1 x.2 then (if v then (!x.1, !x.2) else x) else (if u then (!x.1, !x.2) else x) := by
  have four := the_four_steps_keep_the_tie_and_lose_nothing_and_are_different.1
  have fix := such_a_step_is_fixed_by_where_it_takes_one_state_of_each_tie
  rcases a_step_that_keeps_the_tie_takes_each_state_to_itself_or_to_it_with_both_members_turned p hp
      (false, false) with h0 | h0 <;>
    rcases a_step_that_keeps_the_tie_takes_each_state_to_itself_or_to_it_with_both_members_turned p hp
      (false, true) with h1 | h1
  · refine ⟨false, false, fun x => congrFun (fix p _ hp hpi (four false false).1 (four false false).2 ?_ ?_) x⟩
    · rw [h0]; rfl
    · rw [h1]; rfl
  · refine ⟨false, true, fun x => congrFun (fix p _ hp hpi (four false true).1 (four false true).2 ?_ ?_) x⟩
    · rw [h0]; rfl
    · rw [h1]; rfl
  · refine ⟨true, false, fun x => congrFun (fix p _ hp hpi (four true false).1 (four true false).2 ?_ ?_) x⟩
    · rw [h0]; rfl
    · rw [h1]; rfl
  · refine ⟨true, true, fun x => congrFun (fix p _ hp hpi (four true true).1 (four true true).2 ?_ ?_) x⟩
    · rw [h0]; rfl
    · rw [h1]; rfl

/-- 12. The quarter turn of the pair turns the tie over, and done twice turns both members. -/
theorem the_quarter_turn_of_the_pair_turns_the_tie_over_and_done_twice_turns_both_members :
    ∀ x : Bool × Bool,
      Bool.xor x.2 (!x.1) = !(Bool.xor x.1 x.2) ∧
      (((x.2, !x.1) : Bool × Bool).2, !((x.2, !x.1) : Bool × Bool).1) = (!x.1, !x.2) := by
  decide

/-- 13. No step that keeps the tie is the quarter turn, and none that keeps the tie and loses nothing has the
quarter turn as its double. -/
theorem so_no_step_that_keeps_the_tie_is_the_quarter_turn_or_has_it_as_its_double
    (p : Bool × Bool → Bool × Bool) (hp : ∀ x, Bool.xor (p x).1 (p x).2 = Bool.xor x.1 x.2) :
    (¬ ∀ x : Bool × Bool, p x = (x.2, !x.1)) ∧
    (Injective p → ¬ ∀ x : Bool × Bool, p (p x) = (x.2, !x.1)) := by
  refine ⟨fun hq => ?_, fun hpi hq => ?_⟩
  · have h := hp (false, false)
    rw [hq (false, false)] at h
    exact absurd h (by decide)
  · have h := hq (false, false)
    rw [and_if_it_loses_nothing_it_done_twice_is_doing_nothing p hp hpi (false, false)] at h
    exact absurd h (by decide)

end APFB06.AStepThatLosesNothing

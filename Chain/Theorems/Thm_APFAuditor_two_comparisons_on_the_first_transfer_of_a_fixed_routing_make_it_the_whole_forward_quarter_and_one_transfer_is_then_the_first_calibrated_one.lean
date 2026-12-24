/-
name: APFAuditor_two_comparisons_on_the_first_transfer_of_a_fixed_routing_make_it_the_whole_forward_quarter_and_one_transfer_is_then_the_first_calibrated_one
title: Two comparisons on the first transfer of a fixed routing make it the whole forward quarter, and one transfer is then the first calibrated one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 245, 21 December 2026, Closet auditor/245, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 On the two synchronized banks of Seeker 347, with one fixed supplier for each of sixteen gates.
 1. localTest: the comparisons hold after any positive number of ordinary updates.
 2. previous, firstForward, first, positive: if some number of transfers gives a quarter either way, and the first passes, the first is the forward quarter, and is the earliest.
 3. overrun, alternatives: three transfers the forward way read as a quarter back; and the delayed and the backward routings fail the comparisons.
note: That a joint's first answer must pass is a premise. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TheComparisonsOnFourGatesAfterTheFirstTransfer
import Theorems.Thm_APFSeeker_a_wire_that_finishes_at_its_first_joint_rest_after_two_exchanges_and_a_proof_that_a_mismatch_in_both_rings_before_each_leaves_one
import Definitions.Def_APFSeeker_S347_TheSplitExchangeAndTheRenamingsOfSixteenGates

set_option autoImplicit false

namespace Auditor245

open Seeker Seeker.Interface149 Seeker.Columns347 Seeker.Clock347

open APFPaper5.K1 APFOccupant.AnyRings APFOccupant.RingWords LawsOfForm APFOne

theorem localTest (p : Phase) (n : ℕ) : test (eight p) (advanced p n) := by
  have stop : eightStep (!input p) (advanced p 3) = advanced p 3 := by
    funext i
    fin_cases p <;> fin_cases i <;> rfl
  have done (m : ℕ) : advanced p (3 + m) = advanced p 3 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      unfold advanced at *
      rw [Nat.add_succ 3 m,Function.iterate_succ_apply']
      rw [ih]
      exact stop
  by_cases h : 3 ≤ n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [done]
    unfold test
    fin_cases p <;> decide
  · unfold test
    interval_cases n <;> fin_cases p <;> decide

variable {P : Slot → Slot} {n : ℕ} {d : Bool}

/-- A role supplied the same way on both banks determines its predecessor
in the final quarter cycle. No bank-equivariance hypothesis is used. -/
theorem previous (e : endpoint P n d) {i : Role} (a : takes P (turn d i)) :
    takes P i := by
  intro b
  let x : Slot := (b,i)
  have r : (P^[n] x).2 = turn d i := calibrated e x
  have s : (P (P^[n] x)).2 = Orbit344.src (turn d i) := by
    have z : P^[n] x = ((P^[n] x).1,turn d i) := Prod.ext rfl r
    conv => lhs; arg 1; arg 1; rw [z]
    exact a _
  have c : P (P^[n] x) = P^[n] (P x) := commute P 1 n x
  rw [c,calibrated e (P x)] at s
  have w : Orbit344.src (turn d i) = turn d (Orbit344.src i) := by cases d <;> rfl
  rw [w] at s
  have z := congrArg (turn (!d)) s
  have inv (v : Role) : turn (!d) (turn d v) = v := by
    simpa only [Bool.not_not] using back (!d) v
  rw [inv,inv] at z
  exact z

theorem firstForward (e : endpoint P n d) (u : passes P) :
    ∀ i, takes P i := by
  have a : takes P 0 := by
    intro b
    exact Orbit344.separate _ _ (fun p => (u b p).1)
  have t : takes P 1 ∧ takes P 4 ∧ takes P 5 := by
    cases d
    · have h5 : takes P 5 := previous e a
      have h4 : takes P 4 := previous e h5
      exact ⟨previous e h4,h4,h5⟩
    · have h1 : takes P 1 := previous e a
      have h4 : takes P 4 := previous e h1
      exact ⟨h1,h4,previous e h4⟩
  have z : takes P 2 := by
    intro b
    apply Orbit344.separate
    intro p
    apply (u b p).2
    · exact congrArg (eight p) (t.1 b)
    · exact congrArg (eight p) (t.2.2 b)
  have s : takes P 3 ∧ takes P 6 ∧ takes P 7 := by
    cases d
    · have h7 : takes P 7 := previous e z
      have h3 : takes P 3 := previous e h7
      exact ⟨h3,previous e h3,h7⟩
    · have h6 : takes P 6 := previous e z
      have h3 : takes P 3 := previous e h6
      exact ⟨h3,h6,previous e h3⟩
  intro i
  fin_cases i
  exact a
  exact t.1
  exact z
  exact s.1
  exact t.2.1
  exact t.2.2
  exact s.2.1
  exact s.2.2

theorem first (e : endpoint P n d) (u : passes P)
    (minimal : ∀ m < n, ¬ endpoint P m true) : n = 1 ∧ d = true := by
  have h : endpoint P 1 true := fun b i p => congrArg (eight p) (firstForward e u i b)
  have nz : n ≠ 0 := by
    intro r
    subst n
    have q : (3 : Role) = turn d 3 := calibrated e Pair347.A
    cases d <;> revert q <;> decide
  have nn : n = 1 := by
    by_contra hn
    exact minimal 1 (by omega) h
  subst n
  refine ⟨rfl,?_⟩
  have t : turn true 3 = turn d 3 := (calibrated h Pair347.A).symm.trans (calibrated e Pair347.A)
  cases d
  · revert t; decide
  · rfl

theorem positive (e : endpoint P n d)
    (localPath : ∀ (b : Bool) (p : Phase), ∃ m : ℕ,
       (fun i => eight p (P (b,i)).2) = advanced p m)
    (minimal : ∀ m < n, ¬ endpoint P m true) : n = 1 ∧ d = true := by
  apply first e _ minimal
  intro b p
  obtain ⟨m,h⟩ := localPath b p
  rw [h]
  exact localTest p m

/-- An eventual opposite quarter is possible by over-running the first return. -/
theorem overrun : passes (across true) ∧ endpoint (across true) 3 false := by
  refine ⟨?_, fun _ _ _ => rfl⟩
  intro b p
  exact ⟨rfl,fun _ _ => rfl⟩

theorem alternatives :
    endpoint delayed 2 true ∧ ¬ passes delayed ∧ ¬ passes (across false) := by
  refine ⟨?_,?_,?_⟩
  · intro b i p
    cases b <;> fin_cases i <;> rfl
  · intro h
    have k := firstForward (P := delayed) (n := 2) (d := true)
      (by intro b i p; cases b <;> fin_cases i <;> rfl) h 0 true
    revert k
    decide
  · intro h
    have k := firstForward (eitherWay false).2.2.1 h 0 true
    revert k
    decide

end Auditor245

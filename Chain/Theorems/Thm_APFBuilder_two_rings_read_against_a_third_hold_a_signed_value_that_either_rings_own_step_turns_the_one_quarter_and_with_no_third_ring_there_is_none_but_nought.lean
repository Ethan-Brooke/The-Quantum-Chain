/-
name: APFBuilder_two_rings_read_against_a_third_hold_a_signed_value_that_either_rings_own_step_turns_the_one_quarter_and_with_no_third_ring_there_is_none_but_nought
title: Two rings read against a third hold a signed value that either ring's own step turns the one quarter, and with no third ring there is none but nought
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 21 December 2026 (MSG builder 610), on the author's "yes" of 22:27 (record 250) and
 Sib 656 to 658; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. In the rebuilt context with three rings, take the Auditor's value of rings 1 and 2 read against ring 0. It is read off the
    physical objects. When either of the two takes its own step, which is its original knock, the value takes that one step too, in
    the same sense.
 2. So the value does not tell which of the two took the step, though the two objects differ.
 3. The common knock leaves it alone. A step of the ring they are read against turns it over. It is never nought.
 4. With two rings and no third, any reading of the objects that either ring's step turns a quarter is nought (Auditor 275).
note: The two members here are two rings of one context. That P10's two occupants are so held is not shown. The value is a pair of two rings' signs, and joints that are not such a pair are not made here. P10 is not derived, and stays counted once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_WhatTwoRingsHoldTogetherReadAgainstAThirdOnThePhysicalObjects
import Theorems.Thm_APFBuilder_the_old_lists_side_of_a_place_is_told_by_nothing_whether_two_sides_are_alike_is_told_and_drawing_one_ring_over_the_other_is_no_hold
import Theorems.Thm_APFAuditor_two_rings_read_only_against_each_other_have_no_signed_joint_that_each_rings_own_knock_turns_a_quarter_and_two_rings_read_against_a_third_have_one
import Definitions.Def_APFBuilder_TheInputOfARingAndTheWireThatDrawsOneRingOverTheOther
import Definitions.Def_APFAuditor_OneRingsKnockTheNoughtJointAndThePairOfSignsReadAgainstAReferenceRing

set_option autoImplicit false

namespace APFBuilder.OccupantRebuilt

open APFPaper1.Continuation APFB06 APFPaper6.TurnRule3 APFPaper6.TwoWays APFAuditor.Home275

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFSib.HeldRingWorld (Hold Rd)

section Pair

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

theorem one_knock_is_one {n : ℕ} (k : Fin n) (o : Outs n) : (oneKnock k).act o = one k o := by
  funext p; obtain ⟨r, b⟩ := p
  show xor (o (r, xor b (decide (r = k)))) (xor (decide (r = k)) (b && decide (r = k))) = if r = k then cknock o (r, b) else o (r, b)
  by_cases h : r = k <;> cases b <;> simp [h, cknock]

theorem together_reads (x : m.X 2) (K : Finset (Rd 2)) :
    together m eps C hC (APFB01.physicalClass (CtM m eps C 2) (x, K)) = withReference (m.outs 2 x) := rfl

/-- **22. When either ring takes its own step, what the two hold together takes that one step too,** in one and the same
sense, whatever records are kept before and after. The step is the original knock of that ring. -/
theorem either_rings_step_turns_what_they_hold_together (x : m.X 2) (K K' : Finset (Rd 2)) (r : Fin 2) :
    together m eps C hC (APFB01.physicalClass (CtM m eps C 2) (m.act 2 (oneKnock r.succ) x, K')) =
      jquarter (together m eps C hC (APFB01.physicalClass (CtM m eps C 2) (x, K))) := by
  rw [together_reads, together_reads, m.acts, one_knock_is_one]
  exact three.2.2 r (m.outs 2 x)

/-- **23. So it does not tell which of the two took the step,** though the two objects are not the same. -/
theorem it_does_not_tell_which_took_the_step (x : m.X 2) (K : Finset (Rd 2)) :
    together m eps C hC (APFB01.physicalClass (CtM m eps C 2) (m.act 2 (oneKnock 1) x, K)) =
        together m eps C hC (APFB01.physicalClass (CtM m eps C 2) (m.act 2 (oneKnock 2) x, K)) ∧
      APFB01.physicalClass (CtM m eps C 2) (m.act 2 (oneKnock 1) x, K) ≠
        APFB01.physicalClass (CtM m eps C 2) (m.act 2 (oneKnock 2) x, K) := by
  refine ⟨(either_rings_step_turns_what_they_hold_together m eps C hC x K K 0).trans
    (either_rings_step_turns_what_they_hold_together m eps C hC x K K 1).symm, fun e => ?_⟩
  have e := (same_object_iff_read_alike m eps C hC 2 K _ _).1 e
  rw [m.acts, m.acts, one_knock_is_one, one_knock_is_one] at e
  have c1 := commute (m.outs 2 x) 0
  have c2 := commute (m.outs 2 x) 1
  have e : one (0 : Fin 2) (readAgainst (m.outs 2 x)) = one (1 : Fin 2) (readAgainst (m.outs 2 x)) :=
    c1.symm.trans (e.trans c2)
  have a : (!(readAgainst (m.outs 2 x) (0, true))) = readAgainst (m.outs 2 x) (0, false) := by
    simpa [one, cknock] using congrFun e (0, false)
  have b : readAgainst (m.outs 2 x) (0, false) = readAgainst (m.outs 2 x) (0, true) := by
    simpa [one, cknock] using congrFun e (0, true)
  rw [b] at a
  exact absurd a (by simp)

/-- **24. The common knock of the three rings leaves it alone,** as it must. -/
theorem the_common_knock_leaves_it (x : m.X 2) (K : Finset (Rd 2)) :
    together m eps C hC (APFB01.physicalClass (CtM m eps C 2) (m.act 2 (commonHold 3) x, K)) =
      together m eps C hC (APFB01.physicalClass (CtM m eps C 2) (x, K)) := by
  rw [together_reads, together_reads, m.acts, the_common_hold_is_the_common_knock]
  exact three.2.1 _

theorem four_quarters (p : Joint2) : jquarter (jquarter (jquarter (jquarter p))) = p := by
  obtain ⟨⟨a, b, c, d⟩, ⟨f, g, h, k⟩⟩ := p
  simp [jquarter, quarter]

/-- **25. A step of the ring they are read against turns it over:** each of the two is then read a quarter back, and two
quarters back is the half turn. -/
theorem a_step_of_the_ring_they_are_read_against_turns_it_over (x : m.X 2) (K : Finset (Rd 2)) :
    together m eps C hC (APFB01.physicalClass (CtM m eps C 2) (m.act 2 (oneKnock 0) x, K)) =
      jquarter (jquarter (together m eps C hC (APFB01.physicalClass (CtM m eps C 2) (x, K)))) := by
  have all : one (2 : Fin 3) (one 1 (one 0 (m.outs 2 x))) = cknock (m.outs 2 x) := by
    funext p; obtain ⟨r, b⟩ := p
    fin_cases r <;> simp [one, cknock]
  have h : withReference (cknock (m.outs 2 x)) = jquarter (jquarter (withReference (one 0 (m.outs 2 x)))) := by
    rw [← all]
    exact (three.2.2 1 _).trans (congrArg jquarter (three.2.2 0 _))
  rw [together_reads, together_reads, m.acts, one_knock_is_one, ← three.2.1 (m.outs 2 x), h, four_quarters]

/-- **26. It is never nought.** So it is a signed value, and each step of either ring changes it. -/
theorem it_is_never_nought (s : APFB01.PhysicalState (CtM m eps C 2)) : together m eps C hC s ≠ nilJ := by
  show value _ ≠ nilJ
  generalize (fun o => rdM m eps C hC 2 o s) = v
  intro e
  have a := congrArg (fun t : Joint2 => t.1.r) e
  have b := congrArg (fun t : Joint2 => t.1.x) e
  revert a b
  simp only [value, code, pairOf, nilJ, z]
  generalize v (0, false) = p
  generalize v (0, true) = q
  generalize v (1, false) = p'
  generalize v (1, true) = q'
  revert p q p' q'
  decide

/-- **27. Two rings with no third have no such value** (Auditor 275), on the physical objects of the rebuilt context: any
reading of the objects that either ring's own step turns a quarter is nought. -/
theorem two_rings_alone_have_no_such_value (f : alone m eps C → Joint2) (K : Finset (Rd 1))
    (turned : ∀ (r : Fin 2) (x : m.X 1), f (APFB01.physicalClass (CtM m eps C 1) (m.act 1 (oneKnock r) x, K)) =
      jquarter (f (APFB01.physicalClass (CtM m eps C 1) (x, K)))) (x : m.X 1) :
    f (APFB01.physicalClass (CtM m eps C 1) (x, K)) = nilJ := by
  refine fixed _ ?_
  rw [← turned 0, ← turned 1]
  have o : m.outs 1 (m.act 1 (oneKnock 1) (m.act 1 (oneKnock 0) x)) = m.outs 1 (m.act 1 (commonHold 2) x) := by
    rw [m.acts, m.acts, m.acts, one_knock_is_one, one_knock_is_one, both, the_common_hold_is_the_common_knock]
  have same := the_outputs_and_the_records_are_all_there_is m eps C 1
    (m.act 1 (oneKnock 1) (m.act 1 (oneKnock 0) x), K) (m.act 1 (commonHold 2) x, K) (Prod.ext o rfl)
  exact congrArg f (same.trans (the_common_knock_leaves_the_object m eps C 1 (x, K)))

end Pair

end APFBuilder.OccupantRebuilt

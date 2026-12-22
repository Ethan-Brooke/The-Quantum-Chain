/-
name: APFAuditor_two_rings_read_only_against_each_other_have_no_signed_joint_that_each_rings_own_knock_turns_a_quarter_and_two_rings_read_against_a_third_have_one
title: Two rings read only against each other have no signed joint that each ring's own knock turns a quarter, and two rings read against a third have one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (275), Closet branch auditor/275-6d639fbe, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Suppose a joint is read off two rings, each ring's own knock turns it forward a quarter, and the common knock leaves it alone.
    The two knocks together are the common knock, so the joint equals its own opposite, and is nought.
 2. So no reading of the relative list of two rings is such a joint, except nought. Nor is any reading of the physical objects of
    Sib's world at two rings, with the same records kept.
 3. With three rings, and ring 0 the reference, the pair of the other two's signs is such a joint. It is not nought, the common knock
    leaves it alone, and the knock of either of the two turns it forward a quarter.
note: That the two members of P10 are two rings of one context is a supposition here and is not shown. A phase, a joint kept as raw data, and another way of finding the two members are not ruled out. Item 3 is a map of values, and does not bring a third ring to the original receiver. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_OneRingsKnockTheNoughtJointAndThePairOfSignsReadAgainstAReferenceRing
import Theorems.Thm_APFSib_the_world_of_held_rings_meets_B06s_nine_sentences_with_an_occupant_that_draws_every_listed_output_in_any_context_of_two_rings_or_more
import Definitions.Def_APFSib_WhereTheOccupantOfTheWorldOfHeldRingsSitsWhatItCarriesAndItsWholeProtocol

set_option autoImplicit false

namespace APFAuditor.Home275

open APFPaper6.TurnRule3 APFPaper6.TwoWays

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld

theorem both (x : Outs 2) : one 1 (one 0 x) = cknock x := by
  funext p
  obtain ⟨r,b⟩ := p
  fin_cases r <;> simp [one, cknock]

theorem fixed (p : Joint2) (e : jquarter (jquarter p) = p) : p = nilJ := by
  rcases p with ⟨⟨a,b,c,d⟩,⟨f,g,h,k⟩⟩
  simp [jquarter,quarter] at e
  simp [nilJ]
  all_goals omega

/-- The obstruction is already at three cuts. -/
theorem atThree (F : Outs 2 → Joint2) (x : Outs 2)
    (left : F (one 0 x) = jquarter (F x))
    (right : F (one 1 (one 0 x)) = jquarter (F (one 0 x)))
    (same : F (cknock x) = F x) : F x = nilJ := by
  rw [both,left,same] at right
  exact fixed _ right.symm

theorem noTwo (f : Outs 1 → Joint2)
    (h : ∀ r x, f (readAgainst (one r x)) = jquarter (f (readAgainst x)))
    (v : Outs 1) : f v = nilJ := by
  have t := atThree (fun x => f (readAgainst x)) (place v) (h 0 _) (h 1 _)
    (congrArg f (read_against_one_more_ring_the_common_knock_changes_nothing _).1)
  simpa only [every_combination_is_held] using t

/-- Even the full B01 profile in this world cannot give that exact signed
answer if the two independent turns preserve the same pre-existing book.
The two action laws here are hypotheses on these cuts. -/
theorem noProfile (eps : NNReal) (C : ℕ → NNReal)
    (f : APFB01.PhysicalState (Ct eps C 1) → Joint2) (x : Outs 2) (K : Finset (Rd 1))
    (left : f (APFB01.physicalClass _ (one 0 x,K)) =
      jquarter (f (APFB01.physicalClass _ (x,K))))
    (right : f (APFB01.physicalClass _ (one 1 (one 0 x),K)) =
      jquarter (f (APFB01.physicalClass _ (one 0 x,K)))) :
    f (APFB01.physicalClass _ (x,K)) = nilJ :=
  atThree (fun y => f (APFB01.physicalClass _ (y,K))) x left right
    (congrArg f (the_common_knock_is_not_told eps C 1 (x,K)))

theorem turns (x : Outs 2) (r : Fin 2) : value (one r x) = jquarter (value x) := by
  have nz : ∀ b, z (!b) = -z b := by intro b; cases b <;> decide
  fin_cases r <;> simp [value, pairOf, code, jquarter, quarter, cmul, one, cknock, nz] <;> ring_nf <;> simp

theorem commute (x : Outs 3) (r : Fin 2) :
    readAgainst (one r.succ x) = one r (readAgainst x) := by
  funext p
  obtain ⟨i,b⟩ := p
  by_cases e : i = r
  · subst i
    cases b <;> cases u : x (0,false) <;> cases v : x (0,true) <;>
      simp [readAgainst,one,cknock,Ne.symm (Fin.succ_ne_zero r),u,v,against]
  · simp [readAgainst, one, e, Ne.symm (Fin.succ_ne_zero r)]

theorem three : withReference (fun _ => false) ≠ nilJ ∧
    (∀ x, withReference (cknock x) = withReference x) ∧
    (∀ r x, withReference (one (Fin.succ r) x) = jquarter (withReference x)) := by
  refine ⟨?_,fun x => congrArg value (read_against_one_more_ring_the_common_knock_changes_nothing x).1,?_⟩
  · intro e
    have b := congrArg (fun t : Joint2 => t.1.x) e
    change (2 : ℤ) = 0 at b
    omega
  · intro r x
    unfold withReference
    rw [commute, turns]

end APFAuditor.Home275

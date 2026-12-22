/-
name: APFVoid_a_reading_of_finite_families_depends_on_the_net_counts_alone_exactly_when_deleting_one_opposite_pair_never_changes_it
title: A reading of finite families depends on the net counts alone exactly when deleting one opposite pair never changes it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/multiplicity_096 and opposite_deletion, 22 December 2026, on his yes of 09:46 to MSG builder 615; research,
 carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Let the families allowed be closed under deleting a pair that is present, one member of a kind and one of its reverse. Then a reading, of
    any sort, depends on the net counts alone exactly when no such deletion changes it. No pair is ever put in.
 2. If moreover the reading gives the net count on families with no opposite pair left, it gives the net count on every allowed family.
 3. A control: a cubic reading keeps every cancelling and has the right values on single members, and yet reads two alike as eight.
note: The members deleted are whole members. The Auditor (280): an opposite pair at one output alone need not leave a list of full readings. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheNetCountsOfAFamilyClosureUnderDeletingAnOppositePairAndReadingTheNetCountsAlone

set_option autoImplicit false

namespace Astra.OppositePairCriterion

open Multiset

variable {ι O : Type*} [DecidableEq ι]

variable (D : Multiset ι → Multiset ι → Prop) (R : Multiset ι → Multiset ι → O)

variable {D R}

omit [DecidableEq ι] in
/-- Every intermediate deletion stays in D. The pair is removed only from an
    available presentation containing it. The proof never inserts a fresh pair. -/
theorem eraseCommon (closed : ClosedUnderDeletion D) (inv : PairInvisible D R)
    (p m t : Multiset ι) : D (p+t) (m+t) → D p m ∧ R (p+t) (m+t) = R p m := by
  induction t using Multiset.induction with
  | empty => simp
  | cons i t ih =>
    simp only [add_cons]
    intro ok
    obtain ⟨h,e⟩ := ih (closed i _ _ ok)
    exact ⟨h,(inv i _ _ ok).trans e⟩

/-- Reduce only the pairs already present, even if the starting book is full. -/
theorem normalReport (closed : ClosedUnderDeletion D) (inv : PairInvisible D R)
    {p m : Multiset ι} (ok : D p m) : D (p-m) (m-p) ∧ R p m = R (p-m) (m-p) := by
  have h := eraseCommon closed inv (p-m) (m-p) (p ∩ m)
  have a : p - m + (p ∩ m) = p := Multiset.sub_add_inter p m
  have b : m - p + (p ∩ m) = m := by rw [inter_comm]; exact Multiset.sub_add_inter m p
  rw [a,b] at h
  exact h ok

theorem reducedEqual {p m q s : Multiset ι} (eq : net p m = net q s) :
    p-m=q-s ∧ m-p=s-q := by
  have atKind (i : ι) := congrFun eq i
  constructor <;> apply Multiset.ext.mpr <;> intro i <;>
    have h := atKind i <;> simp only [net] at h <;> simp only [count_sub] <;> omega

/-- The exact criterion for an arbitrary report on the actual admitted domain. -/
theorem criterion (closed : ClosedUnderDeletion D) : PairInvisible D R ↔ ReadsNet D R := by
  constructor
  · intro inv p m q s hp hq eq
    obtain ⟨a,b⟩ := reducedEqual eq
    have e := (normalReport closed inv hp).2
    rw [a,b] at e
    exact e.trans (normalReport closed inv hq).2.symm
  · intro reads i p m hp
    apply reads _ _ _ _ hp (closed i p m hp)
    funext j
    by_cases same : i=j
    · subst j; simp [net]
    · simp [net,Multiset.count_cons_of_ne (Ne.symm same)]

/-- Calibration of the reduced families suffices for an actual numerical reader. -/
theorem calibrated {R : Multiset ι → Multiset ι → ℤ} (closed : ClosedUnderDeletion D)
    (inv : PairInvisible D R) (i : ι)
    (readReduced : ∀ p m, D p m → Disjoint p m → R p m = net p m i)
    {p m : Multiset ι} (ok : D p m) : R p m = net p m i := by
  obtain ⟨admitted,e⟩ := normalReport closed inv ok
  rw [e,readReduced _ _ admitted]
  · simp only [net,count_sub]; omega
  · rw [Multiset.disjoint_left]
    intro x hx hy
    have a := Multiset.count_pos.mpr hx
    have b := Multiset.count_pos.mpr hy
    simp only [count_sub] at a b; omega

/-- Equal reports on every cancelling pair and correct signed singleton prices
    do not enforce an additive numerical scale. -/
theorem cubicControl :
    (∀ k : ℤ, ((k+1)-1)^3 = k^3) ∧ ((1:ℤ)^3=1 ∧ (-1:ℤ)^3= -1) ∧
      (2:ℤ)^3 ≠ 1^3+1^3 := by
  exact ⟨fun k => by ring,by norm_num⟩

end Astra.OppositePairCriterion

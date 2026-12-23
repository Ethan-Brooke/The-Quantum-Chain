/-
name: APFVoid_TheNetCountsOfAFamilyClosureUnderDeletingAnOppositePairAndReadingTheNetCountsAlone
title: The net counts of a family, closure under deleting an opposite pair, and reading the net counts alone
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/multiplicity_096 and opposite_deletion, 22 December 2026, on his yes of 09:46 to MSG builder 615; research,
 carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 1. net: members of a kind less members of its reverse.
 2. ClosedUnderDeletion, PairInvisible, ReadsNet: the families allowed, a reading no deletion changes, and a reading of net counts alone.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Multiset.Lattice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Astra.OppositePairCriterion

open Multiset

variable {ι O : Type*} [DecidableEq ι]

/-- Signed counts of occurrences in the presentation. -/
def net (p m : Multiset ι) (i : ι) : ℤ := (p.count i : ℤ) - m.count i

-- A domain of physically available families and one proposed observable.

variable (D : Multiset ι → Multiset ι → Prop) (R : Multiset ι → Multiset ι → O)

def ClosedUnderDeletion : Prop :=
  ∀ i p m, D (i ::ₘ p) (i ::ₘ m) → D p m

def PairInvisible : Prop :=
  ∀ i p m, D (i ::ₘ p) (i ::ₘ m) → R (i ::ₘ p) (i ::ₘ m) = R p m

def ReadsNet : Prop :=
  ∀ p m q s, D p m → D q s → net p m = net q s → R p m = R q s

variable {D R}

end Astra.OppositePairCriterion

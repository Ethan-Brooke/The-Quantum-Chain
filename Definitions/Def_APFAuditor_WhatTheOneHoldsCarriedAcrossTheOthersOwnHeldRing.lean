/-
name: APFAuditor_WhatTheOneHoldsCarriedAcrossTheOthersOwnHeldRing
title: What the one occupant holds, carried across the other's own held ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 259 and 260, Closet branch auditor/260-b91513ac, 21 December 2026; private research, carried under
 record 196. Definitions are placed apart from theorems and imports pointed at the rows. No statement is changed.
status: definitions only.
statement: in words.
 1. atRing: a family of contexts restricted to one ring, every occurrence, gate and drive kept.
 2. reading: the number a family holds on a ring. across: P6's action, said at a given carrier.
 3. answer: what two occupants hold together, the second's number carried across the first's own ring. whole: a sum.
 4. presents: another carrier that shows the same ordered marks. reflect: a control, with the first number mirrored.
note: answer is record 243's picture, read as what P10's "pairs" means. That reading is world content, disclosed inside P10's one charge (Auditor 259). P5 and P6 alone do not say it.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two

set_option autoImplicit false

namespace Auditor259

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing

variable {n m : ℕ}

abbrev G := GaussianInt

def quarter : G := ⟨0,1⟩

def settled (s : FamilyN n) : Prop := ∀ c ∈ s, ∀ k, held (c k)

/-- Restrict the actual family to one heading. Keep the entire drive and
    all eight gates of that ring in every occurrence, in the original order. -/
def atRing (s : FamilyN n) (k : Fin n) : FamilyN 1 :=
  s.map fun c _ => c k

def reading (s : FamilyN n) (k : Fin n) : G := numN (tallyN s) k

/-- P6 numerical evaluation at an already specified carrier. No claim
    that every context is a physical link. -/
def across (carrier : FamilyN 1) (z : G) : G := reading carrier 0 * z

/-- The semantic step is exactly the literal reading of 243: for this
    pairing, the carrier is the other occupied ring itself. -/
def answer (s : FamilyN n) (t : FamilyN m) (k : Fin n) (j : Fin m) : G :=
  across (atRing s k) (reading t j)

/-- The same transpose works on all summands simultaneously.
    No individual or common rotation is required. -/
def whole (xs : List (FamilyN n × FamilyN m)) (k : Fin n) (j : Fin m) : G :=
  (xs.map fun v => answer v.1 v.2 k j).sum

def markPair (s : St) := (s.2 3,s.2 7)

/-- The same occurrences of the ordered marks suffice, in any order.
    No comparison of the numerical answers occurs in this premise. -/
def presents {n : ℕ} (s : FamilyN n) (k : Fin n) (p : FamilyN 1) :=
  (p.map fun c => markPair (c 0)).Perm (s.map fun c => markPair (c k))

/-- 00 and 10 on the same actual settled ring and its next knock. -/
def base : St := (true, ![false,false,true,false,false,true,true,false])

def A : FamilyN 1 := [fun _ => base]

def D : FamilyN 1 := A.map knockCtx

/-- Allow an independent transfer which conjugates the value before
    ordinary P6 multiplication. No end or place variable is changed. -/
def reflect (s t : FamilyN 1) := star (reading s 0) * reading t 0

end Auditor259

/-
name: APFSib_AnEncounterOfTwoOccupantsTheSameUpToRingNamesAndATurnAndNothingMore
title: An encounter of two occupants, the same up to ring names and a turn, and "nothing more"
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Encounter: who is at one place with which number, and what they hold on n rings. SameHeld: the same up to ring names and
    a turn of the whole.
 2. Either, SameInEvery, NothingMore: named conditions on encounters. p: 2 + i, whose powers are never their own mirrors.
 3. one: one ring.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Sym.Sym2
import Definitions.Def_APFSib_ThreeAtOnePlaceTheLastTwoJoinedFirstAndWhatTwoHoldAsHeldRings
import Theorems.Thm_APFSib_which_joined_first_is_no_fact_says_as_much_as_the_product_and_under_the_opposite_rule_the_first_shows

set_option autoImplicit false

namespace APFSib.TwoLiars

open APFSib.Liar APFSib.Joining

section Encounter

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- `H A z B w x`: A with the number z and B with the number w are at one place, and together hold x on n rings. -/
abbrev Encounter (V : Type*) (n : ℕ) :=
  V → GaussianInt → V → GaussianInt → (Fin n → GaussianInt) → Prop

/-- The same but for the names of the rings and a turn of the whole. -/
def SameHeld (x y : Fin n → GaussianInt) : Prop :=
  ∃ (π : Equiv.Perm (Fin n)) (u : GaussianInt), u ^ 4 = 1 ∧ ∀ k, y k = u * x (π k)

def Either (H : Encounter V n) : Prop := ∀ A z B w x, H A z B w x → H B w A z x

def SameInEvery (H : Encounter V n) : Prop :=
  ∀ (r : Equiv.Perm V) A z B w x, H A z B w x → H (r A) z (r B) w x

def NothingMore (H : Encounter V n) : Prop := ∀ A z B w x y, H A z B w x → H A z B w y → SameHeld x y

end Encounter

/-- Two and a quarter turn: a number whose powers are never their own mirrors. -/
def p : GaussianInt := ⟨2, 1⟩

/-- One ring. -/
def one (x : GaussianInt) : Fin 1 → GaussianInt := fun _ => x

end APFSib.TwoLiars

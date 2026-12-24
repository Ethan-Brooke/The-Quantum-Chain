/-
name: APFSib_AFamilyOfMarksOfNoNamesItsNumberAndWhatAddsAndCancels
title: A family of marks of no names, its number, and what adds and cancels
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, this is additivity (Closet sib/Research/This_is_additivity_2026-12-23), on the author's words to him of 11:15, 23 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: definitions only.
statement: in words.
 Kind, Family: a mark's way and turn, and so many marks of each kind. reverse, number: a mark turned over, and the number held at each way. Adds: the installed sentence. family: the family that some rings make.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Definitions.Def_APFSib_AnyCountOfRingsBetweenEachRingOfTheOneAndEachOfTheOther
import Theorems.Thm_APFSib_if_what_is_read_of_two_is_fixed_by_the_number_that_each_holds_every_ring_of_the_one_has_as_many_rings_with_every_ring_of_the_other_and_with_the_fewest_it_is_one

set_option autoImplicit false

namespace APFSib.ThisIsAdditivity

open APFSib.Proposition APFSib.EachWithEach

/-- a mark's kind: at which way it is, and how far it has turned -/
abbrev Kind (W : Type) := W × (Bool × Bool)

/-- a family of marks: how many of each kind. Marks of one kind have no names. -/
abbrev Family (W : Type) := Multiset (Kind W)

/-- turned right over -/
def reverse (q : Bool × Bool) : Bool × Bool := (!q.1, !q.2)

variable {W : Type} [DecidableEq W]

/-- the number a family holds at a way -/
def number (s : Family W) (i : W) : GaussianInt := (s.map fun k => if k.1 = i then num k.2 else 0).sum

/-- **Oriented multiplicity:** side by side add, and a mark beside its reverse leaves nothing. -/
structure Adds {G : Type} [AddCommGroup G] (F : Family W → G) : Prop where
  add : ∀ s t, F (s + t) = F s + F t
  nothing : ∀ i q, F ({(i, q)} + {(i, reverse q)}) = 0

variable {A B : Type} [Fintype A] [Fintype B] {V : Fin 2 → Type} [∀ t, DecidableEq (V t)] [∀ t, Fintype (V t)]

/-- the family that the rings of the one make -/
def family {C X : Type} [Fintype C] (u : C → X) (x : C → Bool × Bool) : Family X := (Finset.univ : Finset C).val.map fun c => (u c, x c)

end APFSib.ThisIsAdditivity

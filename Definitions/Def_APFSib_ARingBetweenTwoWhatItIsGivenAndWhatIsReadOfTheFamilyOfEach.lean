/-
name: APFSib_ARingBetweenTwoWhatItIsGivenAndWhatIsReadOfTheFamilyOfEach
title: A ring between two, what it is given, and what is read of the family of each
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 put together (Closet sib/Research/P10_put_together_2026-12-23), 23 December 2026, 12:38, on the author's words to him of 12:26, "Ok, can we put this all together and then derive the missing pieces?"; research, carried
 under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Stand, rest: how a ring stands, one of four, and the first. Given: a ring goes on when a form of how the two stand is crossed. Between: at a step of either it goes one quarter on or stays. OfRings, OfRingsRead: what is read of one with one is
 read of such rings. ReadsEach: it adds and cancels in each family. stepped: every mark of a family takes one step.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Definitions.Def_APFSib_AFamilyOfMarksOfNoNamesItsNumberAndWhatAddsAndCancels
import Theorems.Thm_APFSib_what_adds_and_cancels_is_fixed_by_the_number_and_not_the_other_way_and_said_of_what_two_hold_for_each_with_the_other_held_fixed_it_gives_one_ring_count_and_the_pair

set_option autoImplicit false

namespace APFSib.PutTogether

open APFSib.Proposition APFSib.ThisIsAdditivity

/-- how a ring stands: its two outputs, one of four -/
abbrev Stand := Bool × Bool

/-- the first state -/
abbrev rest : Stand := (false, false)

/-- **What a ring is given is a form of how the two stand,** any form at all: marked or unmarked. The ring goes one quarter on when a step of
either crosses it, and stays when it does not. How the ring stands goes by how the two stand (`z`), and not by the order of the steps. -/
structure Given (f : Stand → Stand → Bool) (z : Stand → Stand → Stand) : Prop where
  one : ∀ x y, z (knock x) y = if f (knock x) y = f x y then z x y else knock (z x y)
  other : ∀ x y, z x (knock y) = if f x (knock y) = f x y then z x y else knock (z x y)

/-- **A ring between the two:** at a step of either it goes one quarter on, or it stays. -/
structure Between (z : Stand → Stand → Stand) : Prop where
  one : ∀ x y, z (knock x) y = z x y ∨ z (knock x) y = knock (z x y)
  other : ∀ x y, z x (knock y) = z x y ∨ z x (knock y) = knock (z x y)

variable {V₀ V₁ : Type} [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]

/-- **What is read of one of the one's with one of the other's** is read of rings between them, so many of each, for or against. -/
def OfRings (J : Family V₀ → Family V₁ → GaussianInt) : Prop :=
  ∀ k l, ∃ (n : ℕ) (w : Fin n → GaussianInt) (z : Fin n → Stand → Stand → Stand), (∀ r, Between (z r)) ∧
    ∀ x y, J {(k, x)} {(l, y)} = ∑ r, w r * num (z r x y)

/-- **What is read adds in each,** the other left as it is, and a mark beside its reverse leaves nothing (the installed sentence). -/
structure ReadsEach {G : Type} [AddCommGroup G] (J : Family V₀ → Family V₁ → G) : Prop where
  one : ∀ t, Adds fun s => J s t
  other : ∀ s, Adds (J s)

/-- every mark of a family takes one step -/
def stepped {W : Type} (s : Family W) : Family W := s.map fun m => (m.1, knock m.2)

section however

variable {G : Type} [AddCommGroup G]

/-- What is read of one with one is read of rings between them, **each in any way at all**: one output, both, the other way round, anything. -/
def OfRingsRead (J : Family V₀ → Family V₁ → G) : Prop :=
  ∀ k l, ∃ (n : ℕ) (φ : Fin n → Stand → G) (z : Fin n → Stand → Stand → Stand), (∀ r, Between (z r)) ∧
    ∀ x y, J {(k, x)} {(l, y)} = ∑ r, φ r (z r x y)

end however

end APFSib.PutTogether

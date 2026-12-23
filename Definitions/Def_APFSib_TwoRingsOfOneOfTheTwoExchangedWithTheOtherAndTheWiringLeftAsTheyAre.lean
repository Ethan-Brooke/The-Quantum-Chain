/-
name: APFSib_TwoRingsOfOneOfTheTwoExchangedWithTheOtherAndTheWiringLeftAsTheyAre
title: Two rings of one of the two exchanged, with the other and the wiring left as they are
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, nothing tells which (Closet sib/Research/Nothing_tells_which_2026-12-23), on the author's words to him of 12:15, 23 December 2026, "We know the answer based on our previous physics and Feynman
 analysis?"; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 NothingTellsOfTheOne, NothingTellsOfTheOther: no exchange of the states of two rings at one way shows in what is read.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Logic.Equiv.Basic
import Definitions.Def_APFSib_AnyCountOfRingsBetweenEachRingOfTheOneAndEachOfTheOther
import Theorems.Thm_APFSib_if_what_is_read_of_two_is_fixed_by_the_number_that_each_holds_every_ring_of_the_one_has_as_many_rings_with_every_ring_of_the_other_and_with_the_fewest_it_is_one

set_option autoImplicit false

namespace APFSib.NothingTellsWhich

open APFSib.Proposition APFSib.EachWithEach

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

variable {W : Fin 2 → Type} [∀ t, DecidableEq (W t)]

/-- **Nothing tells which of the one's it was:** exchange the states of two of its rings at one way, the other and the wiring left as they
are, and what is read is the same. -/
def NothingTellsOfTheOne (W : Fin 2 → Type) [∀ t, DecidableEq (W t)] (w : A → B → GaussianInt) : Prop :=
  ∀ (u : A → W 0) (x : A → Bool × Bool) (v : B → W 1) (y : B → Bool × Bool) (a a' : A), u a = u a' →
    read w u (x ∘ Equiv.swap a a') v y = read w u x v y

/-- the same of the other -/
def NothingTellsOfTheOther (W : Fin 2 → Type) [∀ t, DecidableEq (W t)] (w : A → B → GaussianInt) : Prop :=
  ∀ (u : A → W 0) (x : A → Bool × Bool) (v : B → W 1) (y : B → Bool × Bool) (b b' : B), v b = v b' →
    read w u x v (y ∘ Equiv.swap b b') = read w u x v y

end APFSib.NothingTellsWhich

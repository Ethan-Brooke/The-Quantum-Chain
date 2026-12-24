/-
name: APFSib_WhoseRingItIs
title: Whose ring it is
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, whose ring is it (Closet sib/Research/P10_from_one_sentence_2026-12-23, WhoseRing.lean), 23 December 2026, 13:47, message 672; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Whose, moved, OfRingsThatAreSomebodys. The ones, the others, both of theirs or nobodys, and that does not change from step to step.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_RingsOfEightMarksBetweenTwoOverEveryRunOfSteps
import Theorems.Thm_APFSib_If_what_stands_between_two_is_rings_given_only_how_the_two_stand_and_all_that_is_read_adds_and_cancels_then_P10s_two_sentences_follow_and_no_more_is_asked_of_the_rings

set_option autoImplicit false

namespace APFSib.WhoseRing

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFSib.OneSentence APFAuditor.Paths300

/-- **A, in the words of record 247.** `mine`: it is the one's own. `yours`: it is the other's own. Neither changes from step to step. -/
structure Whose (mine yours : Bool) (z : Hist → Stand) : Prop where
  I_step : ∀ h, z (true :: h) = if mine then knock (z h) else z h
  you_step : ∀ h, z (false :: h) = if yours then knock (z h) else z h

def moved (own : Bool) (x q : Stand) : Stand := if own then on x q else q

variable {G : Type} [AddCommGroup G]

variable {V₀ V₁ : Type} [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]

/-- What is read of one of the one's with one of the other's, after any run, is read of rings, each somebody's or nobody's: each ring in any
way at all, and the readings added. -/
def OfRingsThatAreSomebodys (J : Family V₀ → Family V₁ → G) : Prop :=
  ∀ k l, ∃ (n : ℕ) (a b : Fin n → Bool) (z : Fin n → Hist → Stand) (φ : Fin n → Stand → G), (∀ i, Whose (a i) (b i) (z i)) ∧
    ∀ h, ∑ i, φ i (z i h) = J {(k, (pos h).1)} {(l, (pos h).2)}

end APFSib.WhoseRing

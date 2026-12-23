/-
name: APFSib_WhatTwoHoldTogetherAsAFamilyOfPairsAndReadingOnlyThroughMultiplicity
title: What two hold together as a family of pairs and reading only through multiplicity
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, nowhere at all (Closet sib/Research/Nowhere_at_all_2026-12-23), 23 December 2026, 14:43. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: OnlyThrough, together, copies. What is read may be of any kind.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.Multiset.Bind
import Definitions.Def_APFSib_AReadingOfWhatTwoHoldTogether
import Theorems.Thm_APFSib_If_what_two_hold_together_is_only_the_rings_that_both_own_a_turn_of_either_is_one_and_the_same_turn_for_any_reader_and_with_what_is_read_adding_P10s_two_sentences_follow

set_option autoImplicit false

namespace APFSib.Nowhere

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing

variable {W V₀ V₁ X : Type} [DecidableEq W] [DecidableEq V₀] [DecidableEq V₁]

/-- read only through oriented multiplicity: two families of one number are read alike. What is read may be of any kind. -/
def OnlyThrough (F : Family W → X) : Prop := ∀ s s', number s = number s' → F s = F s'

/-- **What two hold together:** each mark of the one's with each of the other's, on a ring that is both of theirs, and so as many quarters on as
the two have gone. -/
def together (s : Family V₀) (t : Family V₁) : Family (V₀ × V₁) := (s ×ˢ t).map fun p => ((p.1.1, p.2.1), on p.1.2 p.2.2)

/-- so many copies of a family, each turned so far -/
def copies {W : Type} (c : Multiset Stand) (s : Family W) : Family W := (c.map fun q => s.map fun m => (m.1, on q m.2)).sum

end APFSib.Nowhere

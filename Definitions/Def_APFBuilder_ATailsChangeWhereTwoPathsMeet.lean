/-
name: APFBuilder_ATailsChangeWhereTwoPathsMeet
title: A change of tails where two paths meet
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the author's words of 09:53 ("the lattice path that is taken vs available"), 10:02 ("What would Feynman suggest and why?"), 10:07 ("We can derive the answer") and 10:16 ("check in
 with sib"); research, under record 196.
status: definitions only.
statement: in words.
 TailsMayBeChanged: what is held is the same whether each goes on by its own path or by the other's. TailsUpToOneChange: the same up to one change for every meeting.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TwoPathsOfHopsOpenToOneOccupantOrTakenOneByEachOfTwo
import Theorems.Thm_APFBuilder_what_two_hold_is_the_difference_when_their_paths_are_read_as_two_open_to_one_and_the_sum_when_read_as_two_taken_so_the_installed_sentence_asks_whether_hops_say_whose

set_option autoImplicit false

namespace APFBuilder.WhereTwoPathsMeet

open APFSib.TheForkOnAnyRings APFBuilder.TheRingTheyHold APFBuilder.ThePassAndTheBill APFBuilder.TakenAndOpen

variable {m n : ℕ} {X : Type*}

/-- **Two paths meet at a place and go on.** Then there are two ways to say who went on where: each goes on by its own, or the two go on
by one another's. What is held is the same for the two. -/
def TailsMayBeChanged (r : Turns m n → X) : Prop :=
  ∀ x p p' q q', held r (x + came (p ++ p') (q ++ q')) = held r (x + came (p ++ q') (q ++ p'))

/-- The same, up to a change `e` that is one and the same for every meeting (a sign, say). -/
def TailsUpToOneChange (r : Turns m n → X) (e : Turns m n) : Prop :=
  ∀ x p p' q q', held r (x + came (p ++ p') (q ++ q')) = held r (x + came (p ++ q') (q ++ p') + e)

end APFBuilder.WhereTwoPathsMeet

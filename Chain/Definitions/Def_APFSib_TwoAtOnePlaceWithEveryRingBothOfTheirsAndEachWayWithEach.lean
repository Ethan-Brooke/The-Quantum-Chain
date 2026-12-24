/-
name: APFSib_TwoAtOnePlaceWithEveryRingBothOfTheirsAndEachWayWithEach
title: Two at one place with every ring both of theirs and each way with each
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, at one place, every ring, two members and each way with each way (Closet sib/Research, four folders of 2026-12-23), 23 December 2026, 16:09 to 16:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: TwoAtOnePlace, stands, back, onIt. How a ring stands, and what stands on it by number.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AllTheRingsOfASideAndTheRingsOfOneOfItsWays
import Theorems.Thm_APFSib_A_step_of_all_of_the_one_is_the_same_act_on_everything_there_as_a_step_of_all_of_the_other_exactly_when_no_ring_is_ones_alone

set_option autoImplicit false

namespace APFSib.EveryRing

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFSib.Nowhere APFBuilder.TheCommonKnock651

open APFSib.EverybodysRing APFSib.AtOnePlace

variable {A B ι X : Type}

/-- **Two at one place.** `a r` is the way of the one that ring `r` is of, if any, and `b r` the way of the other. Every ring there is both of theirs
(16:17), and each way has a ring with each way (16:07, of one mark with one). -/
structure TwoAtOnePlace (a : ι → Option A) (b : ι → Option B) : Prop where
  every_ring_is_both_of_theirs : ∀ r, (a r).isSome = true ∧ (b r).isSome = true
  each_with_each : ∀ k l, ∃ r, a r = some k ∧ b r = some l

/-- how a ring stands when the one has gone `x` and the other `y`, from where it starts; none goes nowhere -/
def stands (a : ι → Option A) (b : ι → Option B) (q : ι → Stand) (x : A → Stand) (y : B → Stand) : Rings ι :=
  fun r => on (on ((a r).elim rest x) ((b r).elim rest y)) (q r)

/-- one step back -/
def back (s : Stand) : Stand := knock (knock (knock s))

/-- what stands on a ring, by number: the product at a way of each; the one's own number at a ring that is its alone; one at a ring of neither -/
def onIt (a : ι → Option A) (b : ι → Option B) (n : A → GaussianInt) (m : B → GaussianInt) (r : ι) : GaussianInt :=
  (a r).elim 1 n * (b r).elim 1 m

end APFSib.EveryRing
